# THE HEAD-POSITIONS FIXTURE — ADR-0029's four-tier cases (spec §6(iii)/(iv)) driven
# through `headPositions` and `joinedTrace`, read by `ci/tests/head-positions.nix` and by the refusal
# cells in `ci/tests-error.nix`.
#
# Topology: `r` is the query root, `r —tacks→ t` (and `r —tacks→ u` for the tie cells). Each
# contributor is its OWN module evaluation of `x : str, default = "RD"`, with a `_file` naming it, so
# a record's `winners` names its contributor and a mis-keyed join is visible.
#
# ★ THE RECORDS ARE A PROTOTYPE OF THE BAND READ'S CONTRACT (spec §8 U1), NOT THE UNIT. The band
# thresholds are the owner's ruling (< 100, < 1000, < 1500, else not moved), read off the nixpkgs
# module system's `highestPrio`: nixpkgs is a ci-only dependency here, on the terms `flake.nix`
# states, and the library under test never sees it. `innerOf` is opaque to the library, so what
# these cells pin is the join's door and its reading of the trace, not the band read itself.
{
  genView,
  genScope,
  lib,
}:
let
  v = genView;
  heads = [
    "force"
    "set"
    "default"
  ];

  bandOf =
    p:
    if p < 100 then
      "force"
    else if p < 1000 then
      "set"
    else if p < 1500 then
      "default"
    else
      null;
  optDecl = {
    options.x = lib.mkOption {
      type = lib.types.str;
      default = "RD";
    };
  };
  recordOf =
    scope: defs:
    let
      ev = lib.evalModules {
        modules = [
          optDecl
        ]
        ++ map (d: {
          _file = "${scope}.nix";
          config.x = d;
        }) defs;
      };
      o = ev.options.x;
      band = bandOf o.highestPrio;
    in
    {
      inherit scope;
      loc = [ "x" ];
      priority = o.highestPrio;
    }
    // (
      if band == null then
        { reason = "unset: default-only"; }
      else
        {
          inherit band;
          value = ev.config.x;
          winners = map (d: d.file) o.definitionsWithLocations;
        }
    );
  # THE RECEIVER (spec §8 U4, gate C2): an evaluation whose definitions of the field are exactly
  # the moved list, seeded by its own declared default.
  receiver =
    moved: (lib.evalModules { modules = [ optDecl ] ++ map (d: { config.x = d; }) moved; }).config.x;

  structure =
    {
      endOfPath ? -1,
      scopes ? [
        "r"
        "t"
      ],
      letters ? [ "tacks" ],
      expression ? "tacks?",
      edges ? {
        tacks = id: if id == "r" then builtins.filter (s: s != "r") scopes else [ ];
      },
    }:
    let
      labels = v.edgeLabels { inherit letters; };
    in
    v.scopeGraph {
      carrier = v.carrier {
        inherit labels;
        relations = v.relations { names = [ "gimp" ]; };
        relatumLabels = v.relatumLabels { names = [ ]; };
        labelWellFormedness = genScope.wellFormed {
          alphabet = labels.letters;
          inherit expression;
        };
        # `$` before every letter: the root's own shorter word beats one continuing on `tacks`,
        # "most specific wins". `endOfPath = 1` is the mutant where continuing beats stopping.
        labelOrder = genScope.labelOrder {
          alphabet = labels.letters;
          layers = [ letters ];
          inherit endOfPath;
        };
        dataOrder = v.dataOrder {
          channel = "selvage";
          keyOf = _: "selvage";
        };
      };
      inherit scopes edges;
      data = [ ];
    };

  placed =
    records:
    lib.concatMap (
      r:
      lib.optional (r ? band) {
        inherit (r) scope;
        head = r.band;
        relation = "gimp";
        datum = [ r.value ];
      }
    ) records;

  positionsOf =
    {
      endOfPath ? -1,
      scopes ? [
        "r"
        "t"
      ],
    }:
    data:
    v.headPositions {
      marks = _: [ ];
      engine = genScope;
      inherit heads data;
      structure = structure { inherit endOfPath scopes; };
      root = "r";
    };

  relationOver =
    pos:
    {
      tieSet ? v.tieSets.union,
      root ? pos.root,
      wellFormed ? _: true,
      marks ? _: [ ],
      dedup ? v.dedups.none,
    }:
    v.viewRelation {
      engine = genScope;
      definition = v.compositions.movement {
        channel = "selvage";
        relation = "gimp";
        inherit (pos) admission order;
        inherit root wellFormed;
        direction = "outbound";
        empty = [ ];
        inherit tieSet;
        combine = v.combines.listAppend;
        inherit dedup;
      };
      inherit marks;
      inherit (pos) orderMark graph;
    };

  cases = {
    k1 = {
      r = [ "R" ];
      t = [ "T" ];
    };
    k2 = {
      r = [ (lib.mkDefault "RD") ];
      t = [ "T" ];
    };
    k3 = {
      r = [ ];
      t = [ (lib.mkDefault "TD") ];
    };
    k4 = {
      r = [ "R" ];
      t = [ (lib.mkForce "TF") ];
    };
    k5 = {
      r = [ (lib.mkOptionDefault "RO") ];
      t = [ ];
    };
    k6 = {
      r = [ ];
      t = [ ];
    };
  };
  recordsOf = k: lib.mapAttrs recordOf cases.${k};

  # One case, end to end. `innerOf` defaults to the right one; `swapped` joins each contributor to
  # the other's record, the mis-keyed arm. `unplaced` names scopes whose moved datum is withheld
  # from `data`; `root` picks the relation's root from the positions; `wellFormed` is the WFD.
  run =
    {
      endOfPath ? -1,
      innerOf ? null,
      unplaced ? [ ],
      root ? pos: pos.root,
      wellFormed ? _: true,
    }:
    k:
    let
      rs = recordsOf k;
      pos = positionsOf { inherit endOfPath; } (
        placed (builtins.filter (r: !(builtins.elem r.scope unplaced)) (builtins.attrValues rs))
      );
      vr = relationOver pos {
        root = root pos;
        inherit wellFormed;
      };
      joined = v.joinedTrace {
        relation = vr;
        placement = {
          mode = "merge";
          path = [ ];
        };
        positions = pos;
        innerOf = if innerOf == null then s: rs.${s} else innerOf rs;
      };
      mentions =
        s:
        builtins.any (x: pos.owners.${x.scope}.scope == s) (vr.contributions ++ vr.shadowed ++ vr.withheld);
    in
    {
      inherit
        rs
        pos
        vr
        joined
        ;
      moved = vr.value;
      received = receiver vr.value;
      substrateMentions = {
        r = mentions "r";
        t = mentions "t";
      };
    };
  swapped =
    rs: s:
    rs.${
      {
        r = "t";
        t = "r";
      }
      .${s}
    };

  # Three scopes under a caller-given shape, joined end to end: `records` are `recordOf` results,
  # and every one with a band is placed. Returns the join's three halves by scope.
  joinOver =
    {
      edges,
      expression,
      records,
      wellFormed ? _: true,
      marks ? _: _: [ ],
      dedup ? v.dedups.none,
    }:
    let
      pos = v.headPositions {
        marks = _: [ ];
        engine = genScope;
        inherit heads;
        structure = structure {
          scopes = [
            "r"
            "t"
            "u"
          ];
          inherit edges expression;
        };
        root = "r";
        data = placed records;
      };
      vr = relationOver pos {
        inherit wellFormed dedup;
        marks = marks pos;
      };
      j = v.joinedTrace {
        relation = vr;
        placement = {
          mode = "merge";
          path = [ ];
        };
        positions = pos;
        innerOf = s: builtins.head (builtins.filter (r: r.scope == s) records);
      };
    in
    {
      joined = map (e: e.contributor) j.joined;
      unset = map (r: r.scope) j.unset;
      unaccounted = map (r: r.scope) j.unaccounted;
    };

  # three contributors, all setting at one structural distance except the root: a within-head tie
  tie =
    tieSet:
    let
      pos =
        positionsOf
          {
            scopes = [
              "r"
              "t"
              "u"
            ];
          }
          (placed [
            (recordOf "t" [ "T" ])
            (recordOf "u" [ "U" ])
          ]);
    in
    (relationOver pos { tieSet = tieSet pos; }).value;

  # Q3: the root sets "R"; the other contributor's authority is a raw `mkForce "TF"` written as its
  # DATUM and placed under the caller-declared head `set`. The door files it by its head letter and
  # never reads the value, so the marker is data and loses to `r` within the one head.
  q3InValue =
    let
      pos = positionsOf { } [
        {
          scope = "r";
          head = "set";
          relation = "gimp";
          datum = [ "R" ];
        }
        {
          scope = "t";
          head = "set";
          relation = "gimp";
          datum = [ (lib.mkForce "TF") ];
        }
      ];
      vr = relationOver pos { };
    in
    {
      moved = map (x: x._type or x) vr.value;
      received = receiver vr.value;
      shadowed = map (s: pos.owners.${s.scope}.scope) vr.shadowed;
      shadowedDatumTypes = map (s: (builtins.head s.datum)._type or "none") vr.shadowed;
    };
  # ADR-0026. A position inherits structural marks, including through a second lift.
  boundary =
    let
      s = genScope;
      letters = [
        "a"
        "b"
      ];
      ord = s.labelOrder {
        alphabet = letters;
        layers = [ letters ];
        endOfPath = -1;
      };
      # r -a-> x, x -b-> y, r -b-> z
      graphOf =
        data:
        v.scopeGraph {
          carrier = v.carrier {
            labels = v.edgeLabels { inherit letters; };
            relations = v.relations { names = [ "rel" ]; };
            relatumLabels = v.relatumLabels { names = [ ]; };
            labelWellFormedness = s.wellFormed {
              alphabet = letters;
              expression = "(a|b)*";
            };
            labelOrder = ord;
            dataOrder = v.dataOrder {
              channel = "k";
              keyOf = _: "k";
            };
          };
          scopes = [
            "r"
            "x"
            "y"
            "z"
          ];
          edges = {
            a = i: if i == "r" then [ "x" ] else [ ];
            b =
              i:
              if i == "x" then
                [ "y" ]
              else if i == "r" then
                [ "z" ]
              else
                [ ];
          };
          inherit data;
        };
      datum = scope: d: {
        inherit scope;
        relation = "rel";
        datum = [ d ];
      };
      at = scope: head: {
        inherit scope head;
        relation = "rel";
        datum = [ "${scope}.${head}" ];
      };
      mark = name: admits: { inherit name admits; };
      none = _: [ ];
      only =
        id': m: id:
        if id == id' then [ m ] else [ ];
      shutR = only "r" (mark "wall" (_: false));
      noB = mark "noB" (l: l != "b");
      noA = mark "noA" (l: l != "a");
      view =
        {
          graph,
          orderMark,
          admission,
          order,
          root,
          direction ? "outbound",
        }:
        marks:
        let
          r = v.viewRelation {
            engine = s;
            inherit marks orderMark graph;
            definition = v.compositions.movement {
              channel = "k";
              relation = "rel";
              inherit
                root
                admission
                order
                direction
                ;
              wellFormed = _: true;
              tieSet = v.tieSets.union;
              empty = [ ];
              combine = v.combines.listAppend;
              dedup = v.dedups.none;
            };
          };
        in
        {
          inherit (r) value;
          withheld = builtins.sort builtins.lessThan (
            map (w: "${w.scope} ${w.label} ${builtins.concatStringsSep "," w.marks}") r.withheld
          );
          losers = map (c: c.datum) r.shadowed;
        };
      P =
        sc: h:
        builtins.toJSON [
          sc
          h
        ];

      table =
        let
          lift =
            marks: data:
            v.headPositions (
              {
                engine = s;
                heads = [
                  "h1"
                  "h2"
                ];
                structure = graphOf [ ];
                root = "r";
                inherit data;
              }
              // marks
            );
          m = marks: { inherit marks; };
          run' =
            pos: extra: marks:
            builtins.removeAttrs (view (
              {
                inherit (pos)
                  graph
                  orderMark
                  admission
                  order
                  root
                  ;
              }
              // extra
            ) marks) [ "losers" ];
          run = pos: run' pos { };
          one = [ (at "x" "h1") ];
          both = [
            (at "x" "h1")
            (at "x" "h2")
          ];
          zx = [
            (at "z" "h1")
            (at "x" "h2")
          ];
          p1 = only (P "r" "h1") (mark "p" (_: false));
          twice =
            inner: outer:
            let
              i = lift (m inner) [ ];
              o = v.headPositions {
                engine = s;
                heads = [
                  "g1"
                  "g2"
                ];
                structure = i.graph;
                root = i.root;
                marks = outer;
                data = [
                  {
                    scope = P "x" "h1";
                    head = "g1";
                    relation = "rel";
                    datum = [ "deep" ];
                  }
                ];
              };
            in
            run o none;
          # the lifted graph with a scope of the caller's own hung under <x, h1>
          grown =
            pos:
            pos.graph
            // {
              scopes = pos.graph.scopes ++ [ "new" ];
              edges = pos.graph.edges // {
                a =
                  id:
                  if id == P "x" "h1" then
                    [ "new" ]
                  else if id == "new" then
                    [ ]
                  else
                    pos.graph.edges.a id;
              };
            };
          inboundWf = {
            direction = "inbound";
            root = P "z" "h1";
            admission = s.wellFormed {
              alphabet = [
                "h1"
                "h2"
                "a"
                "b"
              ];
              expression = "(a|b|h1|h2)*";
            };
          };
        in
        {
          t1-shut = run (lift (m shutR) one) none;
          t2-open = run (lift (m none) one) none;
          t3-letter = run (lift (m (only "r" noB)) zx) none;
          t3-letter-open = run (lift (m none) zx) none;
          t3-inner-scope = run (lift (m (only "x" noB)) [
            (at "y" "h1")
            (at "x" "h2")
          ]) none;
          t4-one-position = run (lift (m none) both) p1;
          t5-both = run (lift (m shutR) both) p1;
          t6-disagree = run (lift (m (only "r" noB)) (both ++ [ (at "z" "h1") ])) (only (P "r" "h1") noA);
          t7-same-function-to-both = run (lift (m shutR) one) shutR;
          t8-root-unmarked = (lift (m shutR) one).graph.marks (lift (m shutR) one).root;
          t9-omitted = (lift { } one).root;
          t9-not-a-function = (lift (m [ ]) one).root;
          t9-relation-omits =
            (v.viewRelation (
              builtins.removeAttrs {
                engine = s;
                definition = null;
                graph = null;
                orderMark = null;
                marks = none;
              } [ "marks" ]
            )).name;
          t9-control = (lift (m shutR) one).root;
          t10-twice = twice shutR none;
          t10-twice-open = twice none none;
          t10-twice-outer = twice none (only (P "r" "h1") noA);
          t11-edited-data =
            let
              pos = lift (m shutR) [ ];
            in
            run' pos {
              graph = pos.graph // {
                data = [ (datum (P "x" "h1") "late") ];
              };
            } none;
          t11-edited-data-open =
            let
              pos = lift (m none) [ ];
            in
            run' pos {
              graph = pos.graph // {
                data = [ (datum (P "x" "h1") "late") ];
              };
            } none;
          t12-new-scope =
            let
              pos = lift (m none) one;
            in
            run' pos { graph = grown pos; } none;
          t13-inbound = run' (lift (m (only "r" noB)) [ (at "r" "h1") ]) inboundWf none;
          t13-inbound-open = run' (lift (m none) [ (at "r" "h1") ]) inboundWf none;
          # a mark behind a closed boundary, and a mark's name when only the value is read, are not forced
          t14-lazy =
            (run (lift (m (
              id:
              if id == "x" then
                throw "read"
              else if id == "r" then
                [ (mark (throw "name") (_: false)) ]
              else
                [ ]
            )) one) none).value;
          # Rebuilding a graph drops the carried field. Restore it at the read.
          rebuilt-restored =
            let
              pos = lift (m shutR) one;
            in
            run' pos {
              graph = v.scopeGraph {
                inherit (pos.graph)
                  carrier
                  scopes
                  edges
                  data
                  ;
              };
            } pos.graph.marks;
          rebuilt-open =
            let
              pos = lift (m shutR) one;
            in
            run' pos {
              graph = v.scopeGraph {
                inherit (pos.graph)
                  carrier
                  scopes
                  edges
                  data
                  ;
              };
            } none;
        };

    in
    table;

in
{
  inherit
    boundary
    v
    heads
    structure
    positionsOf
    relationOver
    placed
    recordOf
    run
    swapped
    tie
    joinOver
    q3InValue
    ;
}
