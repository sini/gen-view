# WHICH ITEMS ARE VISIBLE: PATH ORDER, van Antwerpen et al. 2018, Fig. 1.
#
# An item is visible iff at least one admitted route to it is unbeaten, judged against EVERY
# admitted route of its competition group. A construction that drops a route before the routes
# compete loses the item whenever the route it kept is the beaten one, so the graphs here reach one
# scope twice.
#
# Membership cells compare SORTED lists: which items are visible is the subject, and the sequence
# they are listed in has its own cell at the end.
{ genView, genScope, ... }:
let
  f = import ../path-order-fixture.nix { inherit genView genScope; };
  inherit (f) ask edge ranked;
  inherit (f.movementRows)
    row4
    row5
    row6
    row7
    line
    ;
  v = genView;

  sort = builtins.sort builtins.lessThan;
  visible = args: sort (ask args).value;
  sequence = args: (ask args).value;
  refuses = r: !(builtins.tryEval (builtins.deepSeq r.value true)).success;
  report =
    args:
    map (c: {
      inherit (c) scope distance;
      word = map (s: s.label) c.path;
    }) (ask args).contributions;
  without = e: args: args // { edges = builtins.filter (x: x != e) args.edges; };

  # `x` stands on the longer of two routes to `n`, which holds two data.
  sisters =
    keyOf:
    let
      r = ask {
        inherit keyOf;
        contentAt = ordinal: scope: "${scope}-${toString ordinal}";
        data = [
          "x"
          "n"
          "n"
        ];
        edges = [
          (edge "r" "a" "x")
          (edge "x" "a" "n")
          (edge "r" "a" "n")
        ];
      };
    in
    {
      visible = sort (
        map (c: [
          c.element.ordinal
          c.distance
          (builtins.head c.datum)
        ]) r.contributions
      );
      shadowed = map (c: {
        inherit (c.element) ordinal;
        inherit (c) datum distance orders;
      }) r.shadowed;
    };

  # Row 5 under one head letter, with the structure's marks and the caller's.
  lifted =
    structureMarks: callerMarks:
    let
      plain = ask (row5 // { data = [ ]; });
      pos = v.headPositions {
        engine = genScope;
        heads = [ "h" ];
        structure = plain.graph;
        root = "r";
        marks = structureMarks;
        data = map (scope: {
          inherit scope;
          head = "h";
          relation = "content";
          datum = [ scope ];
        }) row5.data;
      };
    in
    sort
      (v.viewRelation {
        engine = genScope;
        inherit (pos) graph orderMark;
        marks = callerMarks pos;
        definition = plain.definition // {
          inherit (pos) root admission order;
        };
      }).value;

  # `$ < inc < up`: `n` is reached by `inc inc` and by `up`, `m` by `inc up`.
  witness = {
    letters = [
      "inc"
      "up"
    ];
    layers = [
      [ "inc" ]
      [ "up" ]
    ];
    data = [
      "n"
      "m"
    ];
    edges = [
      (edge "r" "inc" "x")
      (edge "x" "inc" "n")
      (edge "x" "up" "m")
      (edge "r" "up" "n")
    ];
  };
  swapLabel = l: if l == "inc" then "up" else "inc";
  mirror = witness // {
    layers = [
      [ "up" ]
      [ "inc" ]
    ];
    edges = map (e: e // { label = swapLabel e.label; }) witness.edges;
  };

  # `k` stacked diamonds with content at every scope, `copies` data at each.
  diamonds =
    k: copies:
    let
      s = toString;
      join = i: if i == 0 then "r" else "j${s i}";
      levels = builtins.genList (i: i) k;
      scopes = [
        "r"
      ]
      ++ builtins.concatMap (i: [
        "x${s i}"
        "y${s i}"
        (join (i + 1))
      ]) levels;
    in
    {
      data = builtins.concatLists (builtins.genList (_: scopes) copies);
      edges = builtins.concatMap (i: [
        (edge (join i) "a" "x${s i}")
        (edge (join i) "a" "y${s i}")
        (edge "x${s i}" "a" (join (i + 1)))
        (edge "y${s i}" "a" (join (i + 1)))
      ]) levels;
    };

  # ── THE BRUTE FORCE: Fig. 1 written out, sharing nothing with the library or with gen-scope ──
  # Every acyclic route from `r`, by following the edge list; admission by a POSIX regular
  # expression over the word; the four printed rules, compared pairwise.
  routesOf =
    args:
    let
      go =
        at: seen: steps:
        [ { inherit at steps; } ]
        ++ builtins.concatMap (e: go e.to (seen ++ [ e.to ]) (steps ++ [ e ])) (
          builtins.filter (e: e.from == at && !(builtins.elem e.to seen)) args.edges
        );
    in
    builtins.filter (
      p: builtins.match args.regex (builtins.concatStringsSep "" (map (s: s.label) p.steps)) != null
    ) (go "r" [ "r" ] [ ]);
  precedes =
    rankOf: p: q:
    let
      go =
        i:
        let
          endsP = builtins.length p == i;
          endsQ = builtins.length q == i;
          x = builtins.elemAt p i;
          y = builtins.elemAt q i;
        in
        if endsP then
          !endsQ && rankOf "$" < rankOf y.label
        else if endsQ then
          rankOf x.label < rankOf "$"
        else if x.label == y.label && x.to == y.to then
          go (i + 1)
        else
          rankOf x.label < rankOf y.label;
    in
    go 0;
  figure1 =
    args:
    let
      rankOf = l: args.ranks.${l};
      routes = builtins.filter (p: builtins.elem p.at args.data) (routesOf args);
      unbeaten = builtins.filter (p: !(builtins.any (q: precedes rankOf q.steps p.steps) routes)) routes;
      least = xs: builtins.foldl' (a: b: if b < a then b else a) (builtins.head xs) xs;
      ordinals = builtins.genList (i: i) (builtins.length args.data);
      items = builtins.filter (i: i.at != [ ]) (
        map (ordinal: {
          inherit ordinal;
          at = builtins.filter (p: p.at == builtins.elemAt args.data ordinal) unbeaten;
        }) ordinals
      );
    in
    {
      # One `[ ordinal distance ]` per visible item, the distance its nearest unbeaten route's.
      visible = map (i: [
        i.ordinal
        (least (map (p: builtins.length p.steps) i.at))
      ]) items;
      # Something is hidden AND a scope is reached twice: the graphs that can tell this rule from one
      # that drops routes first.
      telling =
        builtins.length unbeaten < builtins.length routes
        && builtins.any (p: builtins.length (builtins.filter (q: q.at == p.at) routes) > 1) routes;
    };

  # Four scopes, every ordered pair a possible edge under each letter: edges back to the reader,
  # cycles, and content at the reader all occur. The bits are a fixed linear congruential sequence.
  # Two data at one scope in every graph.
  generated =
    let
      nodes = [
        "r"
        "x"
        "y"
        "z"
      ];
      slots = builtins.concatMap (
        from:
        builtins.concatMap (
          to:
          if from == to then
            [ ]
          else
            [
              (edge from "a" to)
              (edge from "b" to)
            ]
        ) nodes
      ) nodes;
      mod = a: b: a - (a / b) * b;
      next = n: mod (n * 1103 + 12345) 65536;
      # `count` draws from `seed`, taken from the high bits.
      drawFrom =
        count: seed:
        (builtins.foldl'
          (
            acc: _:
            let
              n = next acc.state;
            in
            {
              state = n;
              out = acc.out ++ [ (n / 256) ];
            }
          )
          {
            state = seed;
            out = [ ];
          }
          (builtins.genList (i: i) count)
        ).out;
      graphAt =
        seed:
        let
          bits = drawFrom (builtins.length slots + 4) (seed * 977 + 13);
          chosen = builtins.filter (i: builtins.elemAt bits i < 90) (
            builtins.genList (i: i) (builtins.length slots)
          );
          held = builtins.filter (i: builtins.elemAt bits (builtins.length slots + i) < 150) [
            0
            1
            2
            3
          ];
          data = map (builtins.elemAt nodes) held;
        in
        {
          edges = map (builtins.elemAt slots) chosen;
          data = data ++ (if data == [ ] then [ ] else [ (builtins.elemAt data (builtins.length data - 1)) ]);
        };
      languages = [
        {
          expression = "(a|b)*";
          regex = "(a|b)*";
        }
        {
          expression = "a*";
          regex = "a*";
        }
        {
          expression = "a* b*";
          regex = "a*b*";
        }
        {
          expression = "a a|b b*";
          regex = "aa|bb*";
        }
        {
          expression = "(a b)*";
          regex = "(ab)*";
        }
      ];
      orders = [
        {
          layers = [
            [
              "a"
              "b"
            ]
          ];
          endOfPath = -1;
          ranks = {
            a = 0;
            b = 0;
            "$" = -1;
          };
        }
        {
          layers = [
            [
              "a"
              "b"
            ]
          ];
          endOfPath = 1;
          ranks = {
            a = 0;
            b = 0;
            "$" = 1;
          };
        }
        {
          layers = [
            [ "a" ]
            [ "b" ]
          ];
          endOfPath = -1;
          ranks = {
            a = 0;
            b = 1;
            "$" = -1;
          };
        }
        {
          layers = [
            [ "a" ]
            [ "b" ]
          ];
          endOfPath = 2;
          ranks = {
            a = 0;
            b = 1;
            "$" = 2;
          };
        }
      ];
    in
    builtins.concatMap (
      seed: builtins.concatMap (language: map (order: graphAt seed // language // order) orders) languages
    ) (builtins.genList (i: i) 40);
  judge = judgeBy genScope;
  judgeBy =
    engine:
    map (
      args:
      let
        model = figure1 args;
        relation = ask (
          builtins.removeAttrs args [
            "regex"
            "ranks"
          ]
          // {
            inherit engine;
          }
        );
      in
      {
        inherit (model) telling;
        agrees =
          sort (
            map (c: [
              c.element.ordinal
              c.distance
            ]) relation.contributions
          ) == model.visible;
      }
    );
  judged = judge generated;

  # The same graphs under a mark that ranks `b` above `a` and ties stopping with `b`, so that both
  # components have pairs to beat a route by. `orders` is written out from its definition: a component
  # is named iff SOME route of the group parts from the record's by a symbol that component ranks
  # better, the query's only where the mark ties the two.
  attribute = attributeBy genScope;
  attributeBy =
    engine:
    let
      markRanks = {
        a = 1;
        b = 0;
        "$" = 0;
      };
      # The two symbols at which the routes part, or null for one route.
      parting =
        p: q:
        let
          at = i: w: if i == builtins.length w then null else builtins.elemAt w i;
          labelOf = x: if x == null then "$" else x.label;
          go =
            i:
            let
              x = at i p;
              y = at i q;
            in
            if x == null && y == null then
              null
            else if x != null && y != null && x.label == y.label && x.to == y.to then
              go (i + 1)
            else
              {
                p = labelOf x;
                q = labelOf y;
              };
        in
        go 0;
      ordersOf =
        ranks: routes: word:
        let
          partings = builtins.filter (x: x != null) (map (q: parting q.steps word) routes);
          byMark = x: markRanks.${x.p} < markRanks.${x.q};
          byQuery = x: markRanks.${x.p} == markRanks.${x.q} && ranks.${x.p} < ranks.${x.q};
        in
        (if builtins.any byMark partings then [ "orderMark" ] else [ ])
        ++ (if builtins.any byQuery partings then [ "order" ] else [ ]);
    in
    builtins.concatMap (
      args:
      let
        routes = builtins.filter (p: builtins.elem p.at args.data) (routesOf args);
      in
      map
        (c: {
          inherit (c) orders;
          defined = ordersOf args.ranks routes c.path;
        })
        (ask (
          builtins.removeAttrs args [
            "regex"
            "ranks"
          ]
          // {
            markLayers = [
              [ "b" ]
              [ "a" ]
            ];
            markEndOfPath = 0;
            inherit engine;
          }
        )).shadowed
    );
  attributed = attribute generated;

  # The query authority, answering its walk in another order. `byLength` is breadth-first; `dealt` puts
  # every other answer last. Under both, the routes below one prefix are no run of the list.
  reordered =
    order:
    genScope
    // {
      resolve =
        args: evaluated: root:
        let
          answer = genScope.resolve args evaluated root;
        in
        answer // { answers = order answer.answers; };
    };
  byLength = builtins.sort (x: y: builtins.length x.path < builtins.length y.path);
  dealt =
    xs:
    let
      at = builtins.genList (i: i) (builtins.length xs);
      odd = i: i / 2 * 2 != i;
    in
    map (builtins.elemAt xs) (builtins.filter (i: !odd i) at ++ builtins.filter odd at);

  # The generated graphs behind a line of three scopes that every route takes: what the reader reached
  # first, `s` reaches now. The line's scopes hold nothing.
  behindALine =
    let
      moved = scope: if scope == "r" then "s" else scope;
    in
    map (
      args:
      args
      // {
        data = map moved args.data;
        edges = [
          (edge "r" "a" "l")
          (edge "l" "b" "m")
          (edge "m" "a" "s")
        ]
        ++ map (
          e:
          e
          // {
            from = moved e.from;
            to = moved e.to;
          }
        ) args.edges;
      }
    ) (builtins.filter (args: args.expression == "(a|b)*") generated);
in
{
  flake.tests.path-order = {
    # ── MOVEMENT'S MEASURED GRAPHS, letters tied and stopping first ──
    test-movement-row-4 = {
      expr = visible row4;
      expected = [
        "n"
        "x"
      ];
    };
    test-movement-row-5 = {
      expr = visible row5;
      expected = [
        "n"
        "x"
      ];
    };
    test-movement-row-6 = {
      expr = visible row6;
      expected = [
        "n"
        "x"
      ];
    };
    test-movement-row-7 = {
      expr = visible row7;
      expected = [
        "n"
        "x"
      ];
    };
    # The control for all eight: with one route, the nearer source hides the one behind it.
    test-control-one-route-hides-the-further-source = {
      expr = {
        tied = visible line;
        ranked = visible (ranked line);
      };
      expected = {
        tied = [ "x" ];
        ranked = [ "x" ];
      };
    };

    # ── THE RANKED TWINS: the letter every edge carries ranks above one that no edge carries ──
    test-movement-row-4-ranked = {
      expr = visible (ranked row4);
      expected = [
        "n"
        "x"
      ];
    };
    test-movement-row-5-ranked = {
      expr = visible (ranked row5);
      expected = [
        "n"
        "x"
      ];
    };
    test-movement-row-6-ranked = {
      expr = visible (ranked row6);
      expected = [
        "n"
        "x"
      ];
    };
    test-movement-row-7-ranked = {
      expr = visible (ranked row7);
      expected = [
        "n"
        "x"
      ];
    };

    # ── THE ROUTES THAT COMPETE ARE THOSE BOTH SETS OF MARKS LEAVE OPEN ──
    # Row 5 lifted by `headPositions`. `n` lands by the route over `q` alone, so a mark at `q` hides
    # it, whether the structure carries the mark or the caller adds it. A mark at `x` closes a route
    # that is beaten anyway.
    test-a-lifted-graphs-marks-close-routes-before-they-compete =
      let
        shut = id: at: if at == id then [ closed ] else [ ];
        closed = {
          name = "closed";
          admits = _: false;
        };
        open = _: [ ];
      in
      {
        expr = {
          open = lifted open (_: open);
          structure = lifted (shut "q") (_: open);
          caller = lifted open (pos: shut (pos.position "q" "h"));
          control = lifted (shut "x") (_: open);
        };
        expected = {
          open = [
            "n"
            "x"
          ];
          structure = [ "x" ];
          caller = [ "x" ];
          control = [
            "n"
            "x"
          ];
        };
      };

    # ── A BETTER LABEL FIRST WINS, WHATEVER THE LENGTH ──
    # `inc inc` beats `up` at the first step, and it hides `m` at the second.
    test-a-longer-route-by-the-better-label-is-visible = {
      expr = {
        witness = visible witness;
        mirror = visible mirror;
        control = visible (without (edge "r" "up" "n") witness);
      };
      expected = {
        witness = [ "n" ];
        mirror = [ "n" ];
        control = [ "n" ];
      };
    };
    test-the-inbound-arm-competes-over-the-same-routes = {
      expr = {
        witness = visible (witness // { reversed = true; });
        control = visible (without (edge "r" "up" "n") witness // { reversed = true; });
      };
      expected = {
        witness = [ "n" ];
        control = [ "n" ];
      };
    };

    # ── THE TIE IS READ OFF THE VISIBLE SET, NOT OFF A SHORTENED LIST ──
    test-refuse-sees-every-visible-item = {
      expr = {
        refused = refuses (ask (ranked row5 // { tieSet = v.tieSets.refuse; }));
        control = sequence (line // { tieSet = v.tieSets.refuse; });
      };
      expected = {
        refused = true;
        control = [ "x" ];
      };
    };
    # The refusal naming `n` is `testsError.path-order-refusals`'s.
    test-orderedfold-orders-every-visible-item =
      let
        fold = order: { tieSet = v.tieSets.orderedFold { inherit order; }; };
      in
      {
        expr = {
          unlisted = refuses (ask (row5 // fold [ "x" ]));
          listed = sequence (
            row5
            // fold [
              "x"
              "n"
            ]
          );
          control = sequence (line // fold [ "x" ]);
        };
        expected = {
          unlisted = true;
          listed = [
            "x"
            "n"
          ];
          control = [ "x" ];
        };
      };

    # ── TIES UNDER RANKS ──
    test-one-ranked-label-into-two-scopes-leaves-both = {
      expr =
        let
          fork = {
            data = [
              "x"
              "y"
            ];
            edges = [
              (edge "r" "a" "x")
              (edge "r" "a" "y")
            ];
          };
        in
        {
          tied = visible (ranked fork);
          broken = visible (
            ranked fork
            // {
              edges = [
                (edge "r" "a" "x")
                (edge "r" "b" "y")
              ];
            }
          );
        };
      expected = {
        tied = [
          "x"
          "y"
        ];
        broken = [ "x" ];
      };
    };
    test-two-tied-labels-above-a-third =
      let
        three = {
          letters = [
            "a"
            "b"
            "c"
          ];
          data = [
            "x"
            "y"
            "z"
          ];
          edges = [
            (edge "r" "a" "x")
            (edge "r" "b" "y")
            (edge "r" "c" "z")
          ];
        };
      in
      {
        expr = {
          tied = visible (
            three
            // {
              layers = [
                [
                  "a"
                  "b"
                ]
                [ "c" ]
              ];
            }
          );
          broken = visible (
            three
            // {
              layers = [
                [ "a" ]
                [ "b" ]
                [ "c" ]
              ];
            }
          );
        };
        expected = {
          tied = [
            "x"
            "y"
          ];
          broken = [ "x" ];
        };
      };
    test-stopping-tied-with-a-label = {
      expr = {
        tied = visible (ranked line // { endOfPath = 0; });
        broken = visible (ranked line);
      };
      expected = {
        tied = [
          "n"
          "x"
        ];
        broken = [ "x" ];
      };
    };
    test-two-data-at-one-scope-are-two-items = {
      expr = {
        both = visible (
          ranked row5
          // {
            data = [
              "x"
              "n"
              "n"
            ];
          }
        );
        hidden = visible (
          ranked line
          // {
            data = [
              "x"
              "n"
              "n"
            ];
          }
        );
      };
      expected = {
        both = [
          "n"
          "n"
          "x"
        ];
        hidden = [ "x" ];
      };
    };

    # ── THE GENERATED GRAPHS AGAINST FIG. 1's PRINTED RULES ──
    # `telling` counts the cases where something is hidden and a scope is reached twice, so agreement
    # is not agreement over graphs on which every rule answers alike.
    test-the-visible-set-is-figure-1s-on-generated-graphs = {
      expr = {
        cases = builtins.length judged;
        disagree = builtins.length (builtins.filter (j: !j.agrees) judged);
        telling = builtins.length (builtins.filter (j: j.telling) judged);
      };
      expected = {
        cases = 800;
        disagree = 0;
        telling = 196;
      };
    };

    # ── `shadowed`: ONE RECORD PER ⟨element, derivative state⟩ OF THE LOSING ROUTES ──
    test-shadowed-folds-the-losing-routes = {
      expr = {
        twoPerScope = builtins.length (ask (diamonds 6 2)).shadowed;
        control = builtins.length (ask (diamonds 6 1)).shadowed;
      };
      expected = {
        twoPerScope = 36;
        control = 18;
      };
    };
    # `both` counts the records that name two components: a reading that stops at the first node where
    # a route is beaten names one.
    test-orders-name-every-component-that-beats-a-route-on-generated-graphs = {
      expr = {
        records = builtins.length attributed;
        disagree = builtins.length (builtins.filter (x: x.orders != x.defined) attributed);
        both = builtins.length (builtins.filter (x: builtins.length x.defined == 2) attributed);
      };
      expected = {
        records = 1064;
        disagree = 0;
        both = 102;
      };
    };
    # A line every route takes is crossed without ranking anything, and changes no answer behind it.
    test-a-shared-line-changes-nothing-behind-it =
      let
        seen = judge behindALine;
        lost = attribute behindALine;
      in
      {
        expr = {
          cases = builtins.length seen;
          visibleDisagree = builtins.length (builtins.filter (j: !j.agrees) seen);
          telling = builtins.length (builtins.filter (j: j.telling) seen);
          records = builtins.length lost;
          ordersDisagree = builtins.length (builtins.filter (x: x.orders != x.defined) lost);
          both = builtins.length (builtins.filter (x: builtins.length x.defined == 2) lost);
        };
        expected = {
          cases = 160;
          visibleDisagree = 0;
          telling = 84;
          records = 344;
          ordersDisagree = 0;
          both = 48;
        };
      };
    # Which items are visible, and what beats a losing route, do not depend on the order the injected
    # engine walks in. `moved` counts the graphs whose routes each order really moves.
    test-the-answer-does-not-rest-on-the-engines-walk-order =
      let
        graphs = behindALine ++ generated;
        under =
          order:
          let
            engine = reordered order;
          in
          {
            visibleDisagree = builtins.length (builtins.filter (j: !j.agrees) (judgeBy engine graphs));
            ordersDisagree = builtins.length (
              builtins.filter (x: x.orders != x.defined) (attributeBy engine graphs)
            );
            moved = builtins.length (
              builtins.filter (
                args:
                let
                  answers = map (x: { path = x.steps; }) (routesOf args);
                in
                order answers != answers
              ) graphs
            );
          };
      in
      {
        expr = {
          byLength = under byLength;
          dealt = under dealt;
        };
        expected = {
          byLength = {
            visibleDisagree = 0;
            ordersDisagree = 0;
            moved = 404;
          };
          dealt = {
            visibleDisagree = 0;
            ordersDisagree = 0;
            moved = 604;
          };
        };
      };
    # An item can be visible by one route and listed as shadowed for another.
    test-an-item-can-be-visible-and-shadowed = {
      expr =
        let
          r = ask {
            data = [
              "x"
              "n"
            ];
            edges = [
              (edge "r" "a" "n")
              (edge "r" "a" "x")
              (edge "x" "a" "n")
            ];
          };
        in
        {
          visible = sort r.value;
          shadowed = map (c: {
            inherit (c) scope distance orders;
          }) r.shadowed;
        };
      expected = {
        visible = [
          "n"
          "x"
        ];
        shadowed = [
          {
            scope = "n";
            distance = 2;
            orders = [ "order" ];
          }
        ];
      };
    };

    # ── DATA AT ONE SCOPE SHARE A ROUTE'S RESULT, AND KEEP THEIR OWN KEY AND CONTENT ──
    # `n` holds data 1 and 2 and is reached in one step and in two. The key files datum 1 with `x`
    # on the longer route only, so the two routes part `n`'s data differently: sharing by scope alone
    # loses datum 1.
    test-a-key-that-reads-route-and-datum-parts-one-scopes-data = {
      expr = sisters (
        c: if c.scope == "x" || (c.element.ordinal == 1 && builtins.length c.path == 2) then "j" else "k"
      );
      expected = {
        visible = [
          [
            0
            1
            "x-0"
          ]
          [
            1
            1
            "n-1"
          ]
          [
            2
            1
            "n-2"
          ]
        ];
        shadowed = [
          {
            ordinal = 1;
            datum = [ "n-1" ];
            distance = 2;
            orders = [ "order" ];
          }
        ];
      };
    };
    # Under one key both data of `n` lose the longer route, each in a record of its own.
    test-each-shadowed-datum-keeps-its-own-content = {
      expr = (sisters (_: "k")).shadowed;
      expected = [
        {
          ordinal = 1;
          datum = [ "n-1" ];
          distance = 2;
          orders = [ "order" ];
        }
        {
          ordinal = 2;
          datum = [ "n-2" ];
          distance = 2;
          orders = [ "order" ];
        }
      ];
    };

    # ── THE COMPETITION KEY AND THE DISTANCE RULE ARE READ FOR EVERY ROUTE THAT COMPETES ──
    # The refusals by name are `testsError.path-order-refusals`'s.
    test-a-key-that-reads-the-route-can-split-an-item =
      let
        byLength = {
          keyOf = c: toString (builtins.length c.path);
        };
      in
      {
        expr = {
          split = refuses (ask (f.twoRoutes // byLength));
          control = visible (line // byLength);
        };
        expected = {
          split = true;
          control = [
            "n"
            "x"
          ];
        };
      };
    test-a-key-that-throws-on-a-longer-route-throws =
      let
        shortOnly = {
          keyOf = c: if builtins.length c.path > 1 then throw "a route of two steps" else "k";
        };
      in
      {
        expr = {
          two = refuses (ask (f.twoRoutes // shortOnly));
          control = visible (without (edge "p" "a" "n") f.twoRoutes // shortOnly);
        };
        expected = {
          two = true;
          control = [ "n" ];
        };
      };

    # ── THE ROUTE REPORTED IS THE NEAREST VISIBLE ONE, ACROSS DERIVATIVE STATES ──
    test-the-nearest-visible-route-is-reported = {
      expr = {
        nearest = report f.laterState;
        control = report (without (edge "r" "b" "n") f.laterState);
      };
      expected = {
        nearest = [
          {
            scope = "n";
            distance = 1;
            word = [ "b" ];
          }
        ];
        control = [
          {
            scope = "n";
            distance = 2;
            word = [
              "a"
              "a"
            ];
          }
        ];
      };
    };

    # ── THE SEQUENCE ITEMS ARE LISTED IN ──
    # Path order says which items are visible and nothing about their sequence, so letting every route
    # compete moves no item whose visibility it does not change. Each answer here is one a view gave
    # when a scope's nearest route alone competed, and a rule that would list it otherwise is named.
    test-the-sequence-is-not-moved =
      let
        a = from: to: edge from "a" to;
        b = from: to: edge from "b" to;
      in
      {
        expr = {
          # `y` is first walked by a hidden route: a rule that places it there gives `x y z`.
          hidden = sequence {
            expression = "a* b?";
            data = [
              "x"
              "y"
              "z"
            ];
            edges = [
              (a "r" "x")
              (b "r" "y")
              (b "r" "z")
              (a "x" "y")
              (a "y" "x")
              (b "y" "z")
              (a "z" "x")
              (b "z" "y")
            ];
          };
          # `x` stands at a class whose nearest route is hidden only by routes that are not nearest: a
          # rule that reads the visible routes alone gives `y z x`.
          nearestAlone = sequence {
            expression = "(a|b) (a|b)?";
            layers = [
              [ "a" ]
              [ "b" ]
            ];
            endOfPath = 2;
            data = [
              "x"
              "y"
              "z"
            ];
            edges = [
              (a "r" "x")
              (a "r" "y")
              (a "r" "z")
              (a "x" "y")
              (b "x" "z")
              (b "y" "x")
              (b "y" "z")
              (b "z" "y")
            ];
          };
          # `n`'s nearest route is walked after `m`, and a longer one before: a rule that places `n` at
          # the nearest gives `m n`.
          firstOfItsClass = sequence {
            expression = "a* b?";
            endOfPath = 0;
            data = [
              "m"
              "n"
            ];
            edges = [
              (a "r" "p")
              (a "p" "n")
              (a "r" "m")
              (a "r" "n")
              (b "r" "n")
            ];
          };
          # Groups, under a key that reads the route. `n`'s first route is hidden in a group of its own
          # length: a rule that places groups by any route gives `c m n`.
          groups = sequence {
            keyOf = c: toString (builtins.length c.path);
            layers = [
              [ "a" ]
              [ "b" ]
            ];
            data = [
              "c"
              "m"
              "n"
            ];
            edges = [
              (a "r" "q")
              (a "q" "c")
              (b "r" "p")
              (a "p" "n")
              (b "r" "u")
              (a "u" "v")
              (a "v" "m")
              (b "r" "n")
            ];
          };
        };
        expected = {
          hidden = [
            "x"
            "z"
            "y"
          ];
          nearestAlone = [
            "y"
            "x"
            "z"
          ];
          firstOfItsClass = [
            "n"
            "m"
          ];
          groups = [
            "c"
            "n"
            "m"
          ];
        };
      };
  };
}
