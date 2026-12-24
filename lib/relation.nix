# THE VIEW RELATION — a view definition and a scope graph become THE NAMED RESULT.
#
# Manchanda & Warren, Minker 1988 ch. 10, printed 381, names both ends of this: the "view
# definition" is the declaration and the "view relation" is the result. The ACT between them has
# no term at any held primary and so has no identifier here — the two named things are enough, and
# inventing a third name for the arrow would be presenting an unacquired term as acquired.
#
# ── WHAT THE MATERIALIZATION DOES, IN ORDER ─────────────────────────────────────────────────
#  1. effective E = NODE MARKS ∩ DECLARED ADMISSION. The marks are the lifted scope's own, read by
#     the calculus at the source of every edge it considers, so the construction only ever REMOVES
#     edges: WIDENING IS
#     NOT FORBIDDEN, IT IS UNSAYABLE — intersection has no inverse the author can reach, and there
#     is no global dial to disagree with the derivation because the mark IS an input to it.
#     ★ THIS IS THE CALCULUS'S OWN QUERY OVER A SUBGRAPH, NOT AN ADDITION TO IT. `G|M` — G less
#     the edges the marks withhold — is itself a graph in van Antwerpen et al. 2018 Fig. 1's sense,
#     and the effective paths are `L(WFL) ∩ Paths(G|M)`. That is why the mark composes by ∩ and why
#     it cannot be folded into WFL: a node-indexed restriction is not a regular language over L.
#  2. direction — the inbound arm is the query over the LABELLED CONVERSE of `edges(G|M)`, taken
#     AFTER step 1: Mokhov 2017 §5.2's transpose, lifted pointwise per label, over Fig. 1's
#     `Edges ::= s l s`, which is closed under the converse. `data(G)` does not transpose, and of
#     the edges only L's do: an R edge's target is a datum. Bounding first is what makes a mark a
#     property of the AUTHORED edge, never conditional on this query-time field (ADR-0026), and it
#     is `neededBy`'s composition too, so one relation has one boundary semantics. Transpose
#     reverses direction rather than erasing it; reaching the plain transpose through a
#     label-forgetting projection would erase precisely the component the walk reads.
#  3. the walk — a witness-carrying enumeration constrained by E, so `WFL ⊢ p ok` holds of every
#     answer by construction. It is the injected calculus's (`engine.resolve`, mode `witnesses`)
#     over the graph lifted into an evaluated scope; this library steps no derivative.
#  4. nothing is dropped before competition. (NR-Vis) quantifies over every reachable path, so
#     every arrival is a candidate. The projection is a min-fold over `distance` within each
#     element, taken over the arrivals competition left VISIBLE (step 6).
#     ★ A CARRIER KEYED FINER THAN THE DECLARATION IS NOT A MISMATCH, because the projection is
#     part of the materialization and not a chore left to a consumer. The converse does not hold:
#     A DECLARATION MAY NEVER KEY FINER THAN ITS CARRIER, and cannot, since no projection can
#     un-merge what the carrier has already merged.
#  5. (NR-Rel) — at each surviving scope the relation is reached ONCE, AT THE END OF THE PATH,
#     and the datum is filtered by WFD. `data(G)` is a COMPONENT of the graph value, so what is
#     found there was authored before this materialization began: no step of the walk can put a
#     datum where a later step reads one, and a walk-emitted contribution is not a thing that can
#     exist rather than a thing that is filtered out.
#  6. competition — contributions are grouped by k and the surviving-maximal set of each group is
#     taken under the EFFECTIVE order's lexicographic lift: the lexicographic product of the
#     declared ORDER MARK with the declaration's own order, MARK OUTER. An all-tied mark is the
#     identity, so a declaration that marks nothing competes exactly as it did before.
#  7. the tie-set disposition — `union`, `refuse` or `orderedFold`, named by the declaration.
#  8. dedup — declared, and EVERY DROP IS A RECORD.
#  9. the fold — ASSOCIATIVE-ONLY, WITH NO REORDER AND NO DEDUP BY RANK. The lawful shape states
#     it in its own words: "NOTHING IS SORTED, DEDUPED OR FILTERED BY RANK. The list's order IS
#     the authority." ★ A fold over the SORTED answer set requiring a commutative-idempotent
#     monoid is NOT a successor to this and must not be reached for — it is the exact
#     reorder-and-dedup this step forbids. The fold is bracketed as a BALANCED TREE under the arm's
#     declared associativity (`foldCombine`); the list's order is still the authority, and nothing
#     is sorted, deduped or reordered.
#
# ── WHAT IS DELIBERATELY NOT A DECLARATION FIELD ────────────────────────────────────────────
# Boundary marks belong to the NODE: a declaration CONSUMES marks and never sets, waives or names
# them, which is why they are an argument to this function and not a field of the definition. And
# placement, the terminal sink and content transformation are not fields either — folding those in
# would reconstruct the released edge grammar under new names. They live in their own construct
# families (`placement.nix`, `transform.nix`), reachable and separate.
#
# ★★★ THE ORDER MARK IS THE SAME ARGUMENT-NOT-A-FIELD FOR THE SAME REASON, and the reason is the
# whole of what it buys. An order mark declared INSIDE the definition would be a mark the query
# SETS, and a query that sets its own mark can set the identity and decline — which is precisely
# the state a mandate has to be able to bind out of. `def.order` is untouched by this: every
# declaration written before the mark existed means exactly what it meant.
{ prelude, graph }:
let
  inherit (prelude)
    concatMap
    elem
    filter
    foldl'
    head
    length
    map
    sort
    unique
    ;
  enums = import ./enumerations.nix { inherit prelude; };
  refusal = import ./refusal.nix { inherit prelude; };
  carrierLib = import ./carrier.nix { inherit prelude; };
  inherit (refusal)
    refuse
    fields
    decided
    returned
    marksContract
    attrKey
    quote
    renderSubject
    renderValue
    sortNames
    ;
  inherit (carrierLib) elementOf;

  # The marks contract, stated once in `refusal.nix` and read here at this construct's site.
  marksOf = marksContract "viewRelation" "scope";

  indexOf =
    xs: x:
    let
      n = length xs;
      go =
        i:
        if i >= n then
          null
        else if builtins.elemAt xs i == x then
          i
        else
          go (i + 1);
    in
    go 0;

  # `groupsInWalkOrder keyOf xs` — `builtins.groupBy` keyed by `keyOf`, with the GROUPS returned in
  # order of first appearance rather than in attribute-name order.
  #
  # ★ THE DISTINCTION IS THE WHOLE OF STEP 9's LAW SEEN ONE LEVEL UP. `attrNames` sorts
  # lexicographically, so concatenating groups by name would make the result's order a fact about
  # KEY SPELLING and not about the walk. Within a group the order is already the walk's; across
  # groups it has to be too, or the fold's "the list's order is the authority" is authority over
  # an order nobody chose.
  #
  # The order is walk-FIRST appearance because gen-prelude's `unique` builds a key→first-index
  # table with `listToAttrs`, which keeps the FIRST binding of a repeated name, and emits the keys
  # by ascending index — linear in list elements where an `acc ++ [ k ]` fold is quadratic.
  groupsInWalkOrder =
    keyOf: xs:
    let
      grouped = builtins.groupBy (x: attrKey (keyOf x)) xs;
    in
    map (k: {
      key = k;
      members = grouped.${attrKey k};
    }) (unique (map keyOf xs));

  # `bucketAddress x` — step 8's bucket address: `toJSON` over `x` with every LAMBDA replaced by
  # one constant tag. The tag is an ADDRESS, not ADR-0034's type-tagged encoding and not a mint:
  # it selects a bucket and never decides; `same`, Nix `==`, decides. All it owes is to coarsen
  # `==` (`a == b` implies equal addresses), which one tag for every lambda does. ADR-0034's
  # "until it does, that component's collapse is replaced by a refusal rather than by a
  # structural identity" does not reach here: what it refuses is an IDENTITY, and this address
  # mints none (it is also why nothing here is refused: nothing demands an identity).
  # A function-free value addresses byte-identically to `toJSON`. `__toString` is left whole
  # because `toJSON` CALLS it; `outPath` needs no case, because `mapAttrs` is lazy and `toJSON`
  # reads only `outPath` from the tagged set — so a derivation, which refers to itself, is never
  # walked.
  bucketAddress =
    x:
    let
      tag =
        v:
        if builtins.isFunction v then
          { __lambda = null; }
        else if builtins.isList v then
          map tag v
        else if builtins.isAttrs v then
          if v ? __toString then v else builtins.mapAttrs (_: tag) v
        else
          v;
    in
    builtins.toJSON (tag x);

  viewRelation =
    args:
    let
      a = fields "viewRelation" [
        # The resolution calculus (gen-scope), injected: the graph is lifted into its evaluated
        # scope and walked by its `resolve`. REQUIRED, as every authority
        # this library delegates to is: it reaches no evaluator of its own.
        "engine"
        "definition"
        "graph"
        # REQUIRED, and "no marks" is `_: [ ]` written down. A defaulted mark accessor would make
        # the unmarked case a decision nobody made, on the one axis where silence must never read
        # as access.
        "marks"
        # REQUIRED on the same terms, and "no order mark" is the one-layer order over L̂ written
        # down. A defaulted identity would make the unmarked competition a decision nobody made on
        # the one axis that decides who wins, and `labelOrder` already refuses an unranked letter
        # for the same reason: a rank nobody declared is not a rank.
        "orderMark"
      ] args;
      def = elementOf "viewRelation" "definition" "viewDefinition" a.definition;
      g = elementOf "viewRelation" "graph" "scopeGraph" a.graph;
      markOrder = elementOf "viewRelation" "orderMark" "labelOrder" a.orderMark;
      engine =
        if
          builtins.isAttrs a.engine
          && a.engine ? resolve
          && prelude.isFunction a.engine.resolve
          && a.engine ? wellFormed
          && a.engine ? labelOrder
          && a.engine ? mkRoots
          && a.engine ? eval
        then
          a.engine
        else
          refuse "viewRelation" "field 'engine' must be the resolution calculus publishing `resolve`, `wellFormed`, `labelOrder`, `mkRoots` and `eval`; the lift, the walk, the admission and the order are its, and this construct steps no derivative of its own";
      # Restated from checked structure, never read off the element: the
      # admission through the authority's own constructor, the channel's name, and L̂.
      #
      # ★ THE ALPHABET IS HANDED OVER SORTED, because L IS A SET here (`edgeLabels` refuses a
      # duplicate and nothing in this library gives the list an order) while the calculus walks the
      # live letters in its alphabet's list order. Sorting makes the walk order a function of the
      # set — codepoint order, the order the label-keyed accessor record has always enumerated.
      wf = engine.wellFormed {
        alphabet = sortNames def.admission.alphabet;
        expression = def.admission.term;
      };
      name = def.channel.channel;

      # ── 1–3, OUTBOUND: THE GRAPH IS LIFTED INTO AN EVALUATED SCOPE AND THE CALCULUS WALKS IT ────
      # `scopes` are the nodes; a letter `parent` is the calculus's containment
      # and becomes the node record's `.parent` (`mkRoots`' `parentGraph`), a letter `imports` its
      # import relation, and every other letter `l` the attribute `edges-l`. Each is the graph's
      # CHECKED accessor (`checkedEdgesOf`), so a target is refused by the graph's own law where the
      # walk reads it. The marks are this relation's `marks` stamped as the scope's own (`marks`,
      # the importer's stated policy, ADR-0026; D3), so effective E = node marks ∩ admission is the
      # calculus's (ADR-0024: the query over `G|M`), and `withheld` is the record's.
      # The scopes are checked HERE, at this door, before any of them reaches the engine: the
      # engine refuses a non-string node by its own name, and a field this door owns is refused by
      # this door first.
      scopes = refusal.strings "viewRelation" "field 'graph.scopes'" g.scopes;
      checkedEdges = carrierLib.checkedEdgesOf "viewRelation" "graph." g.carrier scopes g.edges;
      letters = g.carrier.labels.letters;
      parentLetter = "parent";
      importsLetter = "imports";
      accessorOf = l: checkedEdges.${l} or (_: [ ]);
      parentEdges = concatMap (
        s:
        let
          ps = accessorOf parentLetter s;
        in
        if length ps > 1 then
          refuse "viewRelation" "scope ${renderSubject s} has ${toString (length ps)} '${parentLetter}' targets (${quote ps}); the letter '${parentLetter}' is the calculus's containment, which is a function — a scope has at most one parent"
        else
          map (t: {
            from = s;
            to = t;
          }) ps
      ) scopes;
      lifted =
        engine.eval { parseParent = _: null; }
          (
            {
              children = _: _: { };
              # A lifted graph carries its structure's marks (`headPositions`). They are the floor and
              # the caller's are added to it: an edge needs every mark of both, so neither can open
              # what the other closes (ADR-0026).
              marks =
                if g ? marks then
                  _self: id: g.marks id ++ marksOf.at a.marks id
                else
                  _self: id: marksOf.at a.marks id;
            }
            // (if elem importsLetter letters then { imports = _self: accessorOf importsLetter; } else { })
            // builtins.listToAttrs (
              map (l: {
                name = "edges-${l}";
                value = _self: accessorOf l;
              }) (filter (l: l != parentLetter && l != importsLetter) letters)
            )
          )
          (
            engine.mkRoots {
              parentGraph =
                if elem parentLetter letters then
                  engine.graph.overlay (engine.graph.nodes scopes) (engine.graph.edges parentEdges)
                else
                  engine.graph.nodes scopes;
            }
          );
      outbound = engine.resolve {
        inherit wf;
        dataFilter = _: true;
        mode = "witnesses";
      } lifted def.root;

      # ── 1–3, INBOUND: THE CONVERSE OVER THE SAME LIFT ──────────────────────────────────────
      # (ADR-0024.) The calculus's `direction = "inbound"` over `lifted`: from a
      # scope each letter steps to the scopes whose authored edge names it, the marks are read at
      # the AUTHORED source before the converse is taken, and `withheld` is the record's. `parent`
      # reads `.parent`, so its converse steps to the scopes a scope contains (a relation, not a
      # containment), and a parent cycle the walk reads is refused by name (D9) as outbound. The
      # lift serves both arms, so a scope with two `parent` targets is refused in either direction.
      inboundRec = engine.resolve {
        inherit wf;
        dataFilter = _: true;
        mode = "witnesses";
        direction = "inbound";
      } lifted def.root;

      inbound = def.direction == "inbound";
      answers = (if inbound then inboundRec else outbound).answers;

      # The distance rule's declared contract is `{ distance; from; label; to; } → int`
      # (`viewDefinition`), and the projection's `<`, `trace`'s order and its canonical image all read what it
      # returns. A non-int is refused by name where it enters, so those comparators never see an
      # operand outside their domain; the check is a thunk in the fold and fires only where the
      # distance is read. A string used to be accepted and compared lexicographically ("10" < "9").
      distanceOf =
        step: d:
        if builtins.isInt d then
          d
        else
          refuse "viewRelation" "channel ${renderSubject name} declares a distance rule that returned ${renderValue d} for the step ${renderSubject step.label} from ${renderSubject step.from} to ${renderSubject step.to}; the rule is `{ distance; from; label; to; } → int`, and the projection compares the distances it returns";

      # Distance, folded along each witness. The residual derivative state — the admission policy
      # still in force at the arrival, a component `shadowed`'s records are keyed on — is the
      # calculus's own `state`, never stepped here. An arrival's `name` is its index in the walk.
      arrivals = prelude.imap0 (i: ans: {
        name = toString i;
        at = i;
        value = arrivalOf ans;
      }) answers;
      arrivalOf = ans: {
        inherit (ans) node path;
        distance = foldl' (
          d: step:
          distanceOf step (
            def.distance {
              distance = d;
              inherit (step) label from to;
            }
          )
        ) 0 ans.path;
        admission = ans.state;
      };

      # 5 — (NR-Rel), over the WALK-INDEPENDENT data component. Reached through `relationEntries`,
      # not the datum-only `relationLookup`, so each contribution carries the component ENTRY'S
      # authored `ordinal` beside its `datum` — `element` is the declaration COORDINATE this entry
      # was read off, fixed at the component and never at the walk: the (a1) precision rider that
      # element identity is `(producer, ordinal)`, never the pair `(l, X)`, and that path-multiplicity
      # never enters it.
      #
      # A CANDIDATE IS ONE ARRIVAL AT THE ENTRIES OF ITS SCOPE THAT SHARE A COMPETITION KEY. `name` and
      # `value` are its arrival and `at` its place in the walk; `key` is the competition key, `entries`
      # what it reaches and `class` their address. `keyOf` is asked of every entry; nothing else is
      # held per arrival and entry.
      contributionOf = m: datum: ordinal: {
        scope = m.node;
        inherit (m) distance path admission;
        inherit (def) relation;
        inherit datum;
        channel = name;
        element = {
          producer = m.node;
          inherit ordinal;
        };
      };
      candidates = concatMap (
        arrival:
        let
          inherit (arrival) name value at;
          held = entriesOnce.${attrKey value.node} or (keyedEntriesAt value.node);
          byKey = builtins.groupBy (
            e:
            let
              c = contributionOf value e.datum e.ordinal;
              k = keyOf c;
            in
            if builtins.isString k then attrKey k else refuseKey c k
          ) held.entries;
          keys = builtins.attrNames byKey;
        in
        if held.entries == [ ] then
          [ ]
        else if length keys == 1 then
          [
            {
              inherit name value at;
              inherit (held) entries class;
              key = head keys;
            }
          ]
        else
          map (key: {
            inherit
              name
              value
              at
              key
              ;
            entries = byKey.${key};
            class = classOf value.node byKey.${key};
          }) (sort (j: k: (head byKey.${j}).ordinal < (head byKey.${k}).ordinal) keys)
      ) arrivals;
      inherit (def.channel) keyOf;
      refuseKey =
        c:
        returned "viewRelation"
          "channel ${renderSubject name}'s competition key 'keyOf', for the contribution at scope ${renderSubject c.scope},"
          "a competition key is a string, because contributions sharing a key compete"
          builtins.isString;
      classOf =
        s: entries:
        attrKey (
          builtins.toJSON [
            s
            (map (e: e.ordinal) entries)
          ]
        );

      # ★★★ THE LOOKUP IS THE PUBLISHED `relationEntries`' OWN DEFINITION, `entriesOf`, NOT A PRIVATE
      # TWIN OF IT — bound once per relation so the restated index is built once —
      # and that is the whole of the fix, because the twin was identical BUT FOR THE REFUSAL. Reaching the data
      # component inline dropped (NR-Rel)'s undeclared-relation check, so a misspelled relation and
      # a declared relation with no datums both answered `[ ]`, indistinguishable in the result.
      # That is the exact failure this library's refusal discipline exists to forbid, reproduced by
      # the library against itself.
      #
      # ★★ IT IS ALSO THE RAW-LAYER DISCIPLINE HOLDING AGAINST ITS OWN AUTHOR: a materialization
      # that reached past a published element into a private near-copy would leave that element a
      # second surface nobody runs, and the calculus hidden behind the composition again.
      #
      # ★★ THERE IS NOTHING HERE ABOUT *WHICH* READING OF THE DATA COMPONENT TO TAKE, BECAUSE THERE
      # IS ONLY ONE. `data` is a component of the graph value, so the datums at a scope are fixed
      # before this materialization begins and no step of it can add one. The discriminator that
      # used to sit at this line — severing the scope's out-edges to find the walk-independent
      # reading — is gone with the divergence that made two readings possible.
      # Each scope's entries are looked up once, however many arrivals reach it.
      entriesOnce = builtins.listToAttrs (
        map (s: {
          name = attrKey s;
          value = keyedEntriesAt s;
        }) scopes
      );
      keyedEntriesAt =
        s:
        let
          entries = map (entry: {
            inherit (entry) datum ordinal;
            scope = s;
            key = attrKey (
              builtins.toJSON [
                s
                entry.ordinal
              ]
            );
          }) (relationAt s);
        in
        {
          inherit entries;
          class = classOf s entries;
        };
      entriesAt = carrierLib.entriesOf g;
      relationAt =
        scope:
        entriesAt {
          inherit scope;
          inherit (def) relation wellFormed;
        };

      # ── THE EFFECTIVE ORDER — the LEXICOGRAPHIC PRODUCT of the mark with the declared order,
      # MARK OUTER ────────────────────────────────────────────────────────────────────────────────
      #   `a <ₑ b  ⟺  a <ₘ b  ∨  (a ≃ₘ b ∧ a <q b)`
      # The query may only refine INSIDE the mark's ties. It can never erase or reverse a pair the
      # mark declares, and an all-tied mark is the identity, under which `<ₑ` is `<q` exactly.
      #
      # ★★ IT IS PER QUERY ROOT, NOT PER NODE, BY CONSTRUCTION AND NOT BY CHOICE. `E` is consumed
      # per STEP, which is what lets its marks be per node. `<` is consumed ONCE PER COMPETITION
      # GROUP, and a group spans scopes — so per-node order marks composed along each arrival path
      # would compare members of ONE group under SEVERAL relations, under which transitivity is not
      # even statable. There is exactly one order per competition, hence one per root.
      #
      # ★★★ AND IT FLATTENS BACK ONTO THE SHIPPED CARRIER rather than putting a pair-keyed
      # comparator at step 6. The composite key of `l` is the pair `(rankₘ l, rank_q l)` under the
      # lex order on pairs; lex on pairs is TOTAL, so the induced relation is a strict WEAK order
      # and the distinct pairs number consecutively with equal pairs sharing a rank. What step 6
      # reads is therefore one ordinary `labelOrder` — `rankOf` and `pathPrecedes` are untouched,
      # and step 6's prefix minimum reads it unchanged. THE PAIR IS AN INTERMEDIATE
      # OF THE COMPOSITION AND NEVER A DURABLE SECOND NUMBER LINE: nothing downstream of the
      # flattening ever sees it.
      #
      # ★ Intersection was the literal transfer and it is NOT what this is. `<ₘ ∩ <q` leaves the
      # carrier — a weak order's incomparability is an equivalence and that class is not closed
      # under ∩ — and it is the FAIL-OPEN direction here, because the composition rule is
      # minimality and removing pairs ENLARGES the antichain. A mark composed by ∩ would be
      # powerless rather than binding.
      # Both ranks are restated from the checked layers under `labelOrder`'s own law, never read
      # off the element, so a forged `rankOf` is inert and every rank is an int
      # by construction. `rankOf` answers for `$` as well as for every letter, so ONE function
      # covers L̂. Bound here, not inside `effectiveOrder`, because step 6's attribution reads them.
      rankUnder =
        o:
        (engine.labelOrder {
          inherit (o) alphabet layers endOfPath;
        }).rankOf;
      markRank = rankUnder markOrder;
      qRank = rankUnder def.order;

      effectiveOrder =
        let
          q = def.order;
          keyOf = l: [
            (markRank l)
            (qRank l)
          ];
          lexLess =
            x: y:
            let
              x0 = builtins.elemAt x 0;
              y0 = builtins.elemAt y 0;
            in
            x0 < y0 || (x0 == y0 && builtins.elemAt x 1 < builtins.elemAt y 1);
          distinct = foldl' (acc: k: if builtins.any (seen: seen == k) acc then acc else acc ++ [ k ]) [ ] (
            map keyOf (q.alphabet ++ [ "$" ])
          );
          ranked = sort lexLess distinct;
          # A layer MAY BE EMPTY, and that is the representation doing its job rather than failing
          # at it: where `$` holds a composite rank no letter shares, the empty layer is how a rank
          # belonging to `$` alone gets written down in a declaration made of letters.
          layers = map (k: filter (l: keyOf l == k) q.alphabet) ranked;
          # L IS A SET — `edgeLabels` refuses a duplicate letter and nothing in this library gives
          # the list an ordering meaning — so the seam below compares the alphabets SORTED. The
          # rendering already is: `quote` sorts, so a raw-order predicate could print two identical
          # lists and claim they differ, which is a diagnostic saying nothing in the shape of one.
          # A forged alphabet carrying a non-string stays unsorted, and a lambda equals no letter,
          # so the seam refuses it by name rather than aborting in the sort.
          asSet = sortNames;
        in
        if asSet q.alphabet != asSet g.carrier.labels.letters then
          # ★★★ THE OTHER HALF OF THE SAME SEAM — THE DECLARATION AGAINST THE GRAPH IT IS COMPOSED
          # WITH. The check below compares the ORDER MARK against the definition; this one compares
          # the DEFINITION against the graph's carrier, and neither implies the other. Both
          # intra-object checks still have nothing to say about it: `viewDefinition` compares a
          # definition's OWN admission against its OWN order and `carrier` a carrier's OWN members
          # against its OWN labels, so a definition wholly over one alphabet and a graph wholly over
          # a disjoint one are each internally consistent and, measured at the rev before this
          # arrived, CONSTRUCTED AND ANSWERED SILENTLY.
          #
          # ★★ AND THE ANSWER IT GAVE IS THE WORST SHAPE AVAILABLE: not an error one layer down but
          # a PLAUSIBLE SHORT ANSWER. `labelWellFormedness` refuses a literal outside its own
          # alphabet, so a foreign admission expression is well-formed over letters the graph does
          # not carry and matches NO edge of it — the walk therefore reaches the root and nothing
          # else, and the materialization returns the root's own datum as though that were the
          # gather. A composition over the wrong graph is indistinguishable from one whose query
          # legitimately found only the root.
          refuse "viewRelation"
            "the definition's alphabet is not the graph's (${quote q.alphabet} vs ${quote g.carrier.labels.letters}); one composition has one L"
        else if markOrder.alphabet != q.alphabet then
          # ★★★ THE SEAM'S OWN REFUSAL, AND IT IS NOT INHERITED FROM ANYWHERE. The two checks that
          # look like they cover this are both INTRA-OBJECT: `viewDefinition` compares a
          # definition's OWN admission against its OWN order, and `carrier` compares a carrier's
          # OWN members against its OWN labels. THIS is where an order authored elsewhere MEETS the
          # declaration's order, and measured at the rev this arrived in, nothing looked across the
          # seam — a definition over one alphabet composed with a graph over a disjoint one
          # CONSTRUCTED AND ANSWERED SILENTLY while both of those checks fired as controls beside
          # it. `carrier`'s "one carrier has one L" is the PATTERN this follows; it was never the
          # enforcer that covered it. Without this, the product is taken over pairs in which one
          # component ranks letters the other has never heard of.
          refuse "viewRelation"
            "orderMark is built over a different alphabet than the definition's `order` (${quote markOrder.alphabet} vs ${quote q.alphabet}); one competition has one L"
        else
          engine.labelOrder {
            inherit (q) alphabet;
            inherit layers;
            endOfPath = indexOf ranked (keyOf "$");
          };

      # 6 — competition, over a STRICT PARTIAL ORDER.
      #
      # ★★★ "NOT BEATEN BY THE MINIMUM" IS WRONG HERE AND THE PROSE THAT CLAIMED IT WAS THE TELL.
      # Struck, quoted so it is not re-introduced: ~~*"the lift is a TOTAL PREORDER on rank words …
      # so minimal reduces to not beaten by the minimum"*~~. Fig. 1's `<l` is a strict PARTIAL
      # order, its lift `<p` is partial too, and a faithful lift of a partial order cannot be
      # total. Under a partial order a group has an ANTICHAIN of minimal elements, and picking one
      # of them as "the minimum" silently shadows everything the others leave visible.
      #
      # THE SURVIVING-MAXIMAL SET IS THEREFORE COMPUTED AS MINIMALITY: a contribution survives iff
      # NOTHING in its group strictly precedes it.
      #
      # ★★ MINIMALITY IS A PREFIX MINIMUM OVER STEP WORDS, AND THAT IS WHAT IS COMPUTED. Write
      # `ŵ = w·$` for a member's step word, each step its label and the scope it reaches. Every
      # member starts at one root, and van Antwerpen 2018 Fig. 1's `<p` recurses only through an
      # equal step: rules 2–4 share one head scope, and rule 1 continues from the scope the shared
      # `l`-edge reaches. `$` occurs only last and `edgeLabels` refuses it as a letter, so the ŵ
      # are prefix-free: two distinct ones first differ at a position `i` inside both, below a
      # shared step prefix `u`, and `<p` decides `a <p b` exactly there, by the ranks of the two
      # symbols' labels. So `c` is minimal iff at EVERY node `u = ĉ[0..i)` of its word the symbol
      # `ĉ[i]` has the minimum label rank among the symbols the group's members take at `u`. Not
      # minimal ⇒ dropped: a `d <p c` diverges from `c` at some `i` with a lower-ranked label, so
      # `d` is at `ĉ[0..i)` and `c` misses that node's minimum. Dropped ⇒ not minimal: a `d` at
      # `ĉ[0..i)` whose symbol ranks below `ĉ[i]` takes a DIFFERENT label, so `i` is their first
      # divergence and `d <p c`. Two symbols with one label into different scopes rank equal, both
      # attain the minimum, and part into different children, which is Fig. 1's "unordered". The
      # minimum is taken over every member at the node, dominated ones included, because
      # minimality quantifies over the whole group.
      #
      # ★★ THE NODE IS THE STEP PREFIX, NEVER THE LABEL PREFIX OR THE RANK PREFIX. Two DISTINCT
      # symbols of ONE rank both attain the minimum at their shared node and then split into
      # DIFFERENT children, where they are never compared again — Fig. 1's prefix order only orders
      # paths that share a prefix. A node keyed by ranks would merge those children, and a third
      # path extending one of them would shadow the other: that drops a genuine survivor
      # (`test-a-rank-tie-between-distinct-labels-does-not-share-survival` pins it). A node keyed by
      # labels merges two scopes reached by one label the same way. A node is the list of members
      # that share its prefix, so the prefix itself is never named. Members part by `toJSON` of the
      # next step, injective on strings and read through `attrKey` because a scope
      # id may carry string context; survival is still decided by `<` on ranks, never by that address.
      #
      # The cost is O(Σ ℓ) over the group's ARRIVALS, ℓ an arrival's path length: they go down the
      # tree of step prefixes together, no prefix is rebuilt, a step they all share costs each one
      # comparison and no record, and an arrival stops where it is beaten or alone. The data at one
      # scope share their arrivals' result, which cannot differ between them: they have one path. The
      # arrivals are every admitted route, so on stacked joins their number is exponential, as the
      # walk's is. `ci/tests/relation.nix` checks the result against the pairwise definition over the
      # published `pathPrecedes`, `ci/tests/path-order.nix` against Fig. 1's rules over routes it lists
      # itself, and `ci/tests-process.nix` pins the cost.
      #
      # ★ THE `seq` IS BOTH ALPHABET REFUSALS' ONLY REACH INTO THE EMPTY CASE, and it is here rather
      # than at the binding because `map` over NO groups would never force the order at all — a
      # cross-alphabet mark, or a definition composed with a foreign graph, on a query that happens
      # to gather nothing would then answer `[ ]` instead of refusing, which is this library's own
      # named defect: an empty answer standing in for a refusal.
      #
      # ★★ A SHARED PREFIX DOES FORCE IT — a member that shares one has its rank read there. A
      # singleton's survival reads none, so this `seq` owns the singleton case beside the empty one.
      # MEASURED by removing it: the two empty-gather cells and the one whose foreign admission reaches
      # the root alone answer instead of refusing. It stays, because without it the order is forced at
      # no reachable point of a query that gathers nothing or one arrival.
      competed = builtins.seq effectiveOrder (
        map (
          grp:
          let
            routes = routesOf grp.members;
            survives = unbeatenAmong routes;
            # The attribution: which component of `<ₑ` holds a pair that shadows `c`. A `d <ₑ c`
            # diverges from `c` at a node `u`, and its pair is the MARK's iff `rankₘ` already
            # separates the two symbols there, the QUERY's iff the mark ties them and `rank_q`
            # separates them. Every such pair's component is named in `orders`, as `withheld`'s
            # `marks` names every mark, so the list is never empty for a shadowed member. It reads
            # every node of a reported member's word and not only the one where it is first beaten, so
            # no beaten route is dropped; a node on no reported member's word names nothing anyone
            # reads, and is not visited. A node that is visited holds EVERY route through it: the
            # rival may be visible, or a losing route that is not reported. Built per group, and only
            # when read.
            blame = builtins.groupBy (b: b.name) (
              concatMap (level: concatMap (blameAt isReported) level.nodes) (
                descend false (filter (g: builtins.any isReported g.routes)) routes
              )
            );
            isReported = r: reported ? ${r.name};
            reported = builtins.listToAttrs losers;
            ordersOf =
              x:
              let
                found = map (b: b.order) (blame.${x.name} or [ ]);
              in
              filter (o: elem o found) [
                "orderMark"
                "order"
              ];
            # One arrival per ⟨element, derivative-state⟩ class of losing arrivals: its nearest one.
            losers = map (cls: nearest cls.members) (
              groupsInWalkOrder
                (
                  x:
                  builtins.toJSON [
                    x.entry.key
                    x.value.admission
                  ]
                )
                (
                  concatMap reachOf (
                    classesBy (
                      x:
                      attrKey (
                        builtins.toJSON [
                          x.class
                          x.value.admission
                        ]
                      )
                    ) (filter (x: !(survives x)) grp.members)
                  )
                )
            );
          in
          {
            inherit (grp) key members;
            inherit survives;
            visible = filter survives grp.members;
            shadowed = map (x: contributionAt x // { orders = ordersOf x; }) losers;
          }
        ) groups
      );
      # A group holds one candidate per arrival, in walk order.
      routesOf = map (x: {
        inherit (x) name;
        inherit (x.value) path;
      });
      unbeatenAmong =
        routes:
        let
          standing = builtins.listToAttrs (concatMap (level: level.won) (descend true (lists: lists) routes));
        in
        x: standing ? ${x.name};
      # A key's group stands where the key is first met in the walk.
      groups =
        let
          members = builtins.groupBy (x: x.key) candidates;
        in
        map (x: {
          inherit (x) key;
          members = members.${x.key};
        }) (firstOfEach candidates);

      # Members reaching the same entries are one class, in walk order of their first member; a class
      # is folded once, however many entries it reaches.
      classesBy =
        address: xs:
        sort (a: b: (head a).at < (head b).at) (builtins.attrValues (builtins.groupBy address xs));
      # A class's nearest arrival, once per entry it reaches.
      reachOf =
        cls:
        let
          x = nearest cls;
        in
        map (entry: {
          inherit (x) name value at;
          inherit entry;
        }) x.entries;
      contributionAt = x: contributionOf x.value x.entry.datum x.entry.ordinal;

      # The descent, one item per round. `nodes` are the prefixes two or more routes still share and
      # part at, each as its symbols: the next step's label, or `$`, its rank, and the routes that take
      # it, which part again at `depth` or below.
      # `won` are the routes no rival can beat from here on: the ones alone at their prefix, and the
      # ones that end there with the least rank. Under `prune` a beaten route stops where it is beaten.
      # Every route below that prefix is beaten there with it, so no later minimum changes. `follow`
      # picks, among the lists the routes part into, the ones to go on with; it takes or leaves a list
      # whole.
      descend =
        prune: follow: routes:
        let
          roundOf =
            round: groups:
            let
              split = builtins.partition (g: length g.routes > 1) groups;
              nodes = map (
                g:
                let
                  depth = partingOf g;
                  below = depth + 1;
                in
                map (
                  routes:
                  let
                    first = (head routes).path;
                    label = if length first == depth then "$" else (builtins.elemAt first depth).label;
                  in
                  {
                    inherit routes label;
                    depth = below;
                    rank = effectiveOrder.rankOf label;
                  }
                ) (builtins.attrValues (builtins.groupBy (symbolAt depth) g.routes))
              ) split.right;
              kept =
                if prune then
                  map (
                    symbols:
                    let
                      least = leastOf (x: x.rank) symbols;
                    in
                    filter (x: x.rank == least) symbols
                  ) nodes
                else
                  nodes;
              next = concatMap (symbols: follow (filter (x: x.label != "$") symbols)) kept;
            in
            {
              # Forced as it is made, so a long path nests no thunks.
              key = builtins.seq (length next) round;
              inherit nodes next;
              won =
                map
                  (r: {
                    inherit (r) name;
                    value = true;
                  })
                  (
                    concatMap (g: g.routes) split.wrong
                    ++ concatMap (concatMap (x: if x.label == "$" then x.routes else [ ])) kept
                  );
            };
        in
        builtins.genericClosure {
          startSet = [
            (roundOf 0 [
              {
                depth = 0;
                inherit routes;
              }
            ])
          ];
          operator = round: if round.next == [ ] then [ ] else [ (roundOf (round.key + 1) round.next) ];
        };
      # What tells a node's routes apart: the next step, or the end. The node fixes the scope the step
      # leaves.
      symbolAt =
        depth: r:
        if length r.path == depth then "$" else attrKey (builtins.toJSON (builtins.elemAt r.path depth));
      # The depth the routes of a list part at. Below it every route takes one step, so there is
      # nothing to rank. Each step is compared with every route's, first with the last one's, which
      # settles most lists: nothing is assumed about the order the engine answers in. It costs one
      # comparison per route and step and allocates no thunk for it: a route that took the steps before
      # `i` has at least `i` of them, so it ends there or has the step.
      partingOf =
        { depth, routes, ... }:
        let
          first = (head routes).path;
          last = (builtins.elemAt routes (length routes - 1)).path;
          paths = map (r: r.path) routes;
          agree =
            i:
            i < length first
            && i < length last
            && (
              let
                step = builtins.elemAt first i;
              in
              builtins.elemAt last i == step
              && builtins.all (p: length p != i && builtins.elemAt p i == step) paths
            );
        in
        if agree depth then
          depth
          + length (
            builtins.genericClosure {
              startSet = [ { key = depth; } ];
              operator = i: if agree (i.key + 1) then [ { key = i.key + 1; } ] else [ ];
            }
          )
        else
          depth;
      leastOf =
        rankAt: xs:
        foldl' (
          least: x:
          let
            here = rankAt x;
          in
          if here < least then here else least
        ) (rankAt (head xs)) (builtins.tail xs);
      # The components that beat each reported route at one node, their ranks least over every symbol
      # taken there.
      blameAt =
        isReported: symbols:
        let
          markAt = x: markRank x.label;
          queryAt = x: qRank x.label;
          least = leastOf markAt symbols;
          beaten =
            order: xs:
            map (r: {
              inherit (r) name;
              inherit order;
            }) (filter isReported (concatMap (x: x.routes) xs));
        in
        beaten "orderMark" (filter (x: markAt x > least) symbols)
        ++ concatMap (
          tied:
          let
            leastTied = leastOf queryAt tied;
          in
          beaten "order" (filter (x: queryAt x > leastTied) tied)
        ) (builtins.attrValues (builtins.groupBy (x: toString (markAt x)) symbols));

      # The projection: min over `distance` among an element's VISIBLE arrivals; a tie keeps the
      # first arrival in walk order. Before competition it would drop a visible path.
      nearest =
        xs:
        foldl' (
          best: x:
          if
            x.value.distance < best.value.distance
            || (x.value.distance == best.value.distance && x.at < best.at)
          then
            x
          else
            best
        ) (head xs) (builtins.tail xs);

      # One item per key, in order of first appearance: `genericClosure` keeps the first
      # item of each `key`.
      firstOfEach =
        xs:
        builtins.genericClosure {
          startSet = xs;
          operator = _: [ ];
        };

      # THE RESULT-ORDER SEAM. Which items are visible is settled above; the sequence they are listed
      # in is decided by these two functions and nowhere else. Neither says which sequence is right:
      # path order is a rule about sets.
      #
      # Every ⟨scope, derivative-state⟩ class has one REPRESENTATIVE, its nearest arrival, and the
      # class stands where the walk first reaches it. An element stands at the first class whose
      # representative no other representative of its group beats, and a group at the first class
      # whose representative carries its key. An element or a group no representative places stands at
      # its first arrival.
      #
      # Two shortcuts, neither of which changes a place. A representative that no ROUTE beats is
      # beaten by no representative, so the representatives compete among themselves only when one
      # that is beaten comes first. And where the key is constant over each element's arrivals, a
      # group holds all of a scope's arrivals or none: its classes are the scope's own, one reached in
      # a single state stands at its first arrival, only the scopes that hold a visible element are
      # placed, and the groups already stand in order.
      elementSequence =
        grp: classes: visibleOf:
        let
          reached = classesBy (x: x.class) grp.members;
          statesOf = classesBy (x: builtins.toJSON x.value.admission);
          oneState = cls: builtins.all (x: x.value.admission == (head cls).value.admission) cls;
          ofGroup =
            if keysReadRoutes then
              representatives grp.members
            else
              concatMap (cls: map (c: nearest c // { inherit (head c) at; }) (statesOf cls)) reached;
          leads =
            let
              names = builtins.listToAttrs ofGroup;
              among = unbeatenAmong (routesOf (filter (x: names ? ${x.name}) grp.members));
            in
            x: grp.survives x || among x;
          placeOfScope =
            cls:
            let
              go =
                cs:
                if cs == [ ] then
                  (head cls).at
                else if leads (nearest (head cs)) then
                  (head (head cs)).at
                else
                  go (builtins.tail cs);
            in
            if oneState cls then (head cls).at else go (statesOf cls);
          led = placesOf (filter leads ofGroup);
          isLed = builtins.listToAttrs (
            map (e: {
              name = e.key;
              value = null;
            }) led
          );
          unled = filter (e: !(isLed ? ${e.key})) (placesOf grp.members);
        in
        if length classes == 1 then
          (head (head classes)).entries
        else
          filter (e: visibleOf ? ${e.key}) (
            if keysReadRoutes then
              sort (a: b: a.at < b.at || (a.at == b.at && a.ordinal < b.ordinal)) (led ++ unled)
            else
              concatMap (p: p.entries) (
                sort (a: b: a.at < b.at) (
                  map (cls: {
                    inherit (head cls) entries;
                    at = placeOfScope cls;
                  }) (filter (cls: visibleOf ? ${(head (head cls).entries).key}) reached)
                )
              )
          );
      groupSequence =
        grps:
        if !keysReadRoutes then
          grps
        else
          map (p: p.grp) (
            sort (a: b: a.at < b.at) (
              map (grp: {
                inherit grp;
                at = (head (representatives grp.members ++ grp.members)).at;
              }) grps
            )
          );
      # Whether two arrivals at one scope part its entries among the keys differently.
      keysReadRoutes =
        length groups > 1
        && builtins.any (
          xs:
          let
            first = builtins.listToAttrs (
              map (x: {
                name = x.key;
                value = x.class;
              }) (filter (x: x.at == (head xs).at) xs)
            );
          in
          builtins.any (x: (first.${x.key} or null) != x.class) xs
        ) (builtins.attrValues (builtins.groupBy (x: attrKey x.value.node) candidates));
      # The members that represent their class, each at the class's place, in order of place.
      representatives =
        members:
        sort (a: b: a.at < b.at) (
          map (x: x // { at = placeOf.${x.name}; }) (filter (x: placeOf ? ${x.name}) members)
        );
      placeOf = builtins.listToAttrs (
        map
          (cls: {
            inherit (nearest cls) name;
            value = (head cls).at;
          })
          (
            builtins.attrValues (
              builtins.groupBy (
                x:
                attrKey (
                  builtins.toJSON [
                    x.value.node
                    x.value.admission
                  ]
                )
              ) candidates
            )
          )
      );
      elementsOf = xs: firstOfEach (concatMap (cls: (head cls).entries) (classesBy (x: x.class) xs));
      # The same, each with the place of its first arrival.
      placesOf =
        xs:
        firstOfEach (
          concatMap (cls: map (e: e // { inherit (head cls) at; }) (head cls).entries) (
            classesBy (x: x.class) xs
          )
        );

      # 6a — the SPANNING REFUSAL, and 6b — the PER-GROUP ELEMENT COLLAPSE. AUTHORSHIP-VISIBILITY:
      # the element is the DECLARATION's, not the walk's, so it competes ONCE regardless of how
      # many paths reach it. This runs over `competed`'s `visible` ONLY — a contribution step 6
      # already shadowed never reaches an element check, or a declaration that competes cleanly
      # would be refused for a rival it already beat.
      #
      # 6a lists each group's surviving elements beside the group's key and groups BY THE ELEMENT KEY,
      # before 6b's collapse. An element found under more than one group key spans groups: `k` split
      # one authored declaration across two competitions, and nothing downstream is handed a set `k`
      # did not define (ADR-0024 ruling 5 — tie-set disposition is within the group k defines, never
      # across groups). Refused by name, not resolved by a priority nobody declared.
      spanningElements = filter (eg: length eg.members > 1) (
        groupsInWalkOrder (p: p.element.key) (
          concatMap (
            grp:
            map (element: {
              inherit element;
              groupKey = grp.key;
            }) (elementsOf grp.visible)
          ) competed
        )
      );

      # 6b runs only once 6a has passed, so every element left is visible under exactly one group and
      # the collapse is LOCAL to that group: a diamond contributes exactly one element and a collision
      # two (distinct producers never share an element key). The arrival kept is the NEAREST visible
      # one, whatever derivative state it ends in.
      competedCollapsed =
        if spanningElements != [ ] then
          let
            eg = head spanningElements;
            keys = map (p: p.groupKey) eg.members;
            element = (head eg.members).element;
          in
          refuse "viewRelation" "channel ${renderSubject name} declares a competition key that SPLITS one element: the datum authored at scope '${element.scope}' (data entry ${toString element.ordinal}) survives under ${toString (length keys)} competition keys (${quote (map builtins.toJSON keys)}), so one authored declaration would contribute once per key; a competition key must be constant over an element's arrivals, and the three contribution fields that can differ across them — admission, distance, path — are path-derived"
        else
          map (
            grp:
            let
              classes = classesBy (x: x.class) grp.visible;
              visibleOf = builtins.groupBy (x: x.entry.key) (concatMap reachOf classes);
            in
            {
              inherit (grp) key shadowed;
              visible = map (e: contributionAt (nearest visibleOf.${e.key})) (
                elementSequence grp classes visibleOf
              );
            }
          ) (groupSequence competed);

      tieRank =
        if def.tieSet.arm == "orderedFold" then
          builtins.listToAttrs (
            concatMap (
              i:
              let
                o = builtins.elemAt def.tieSet.order i;
              in
              if builtins.isString o then
                [
                  {
                    name = builtins.unsafeDiscardStringContext o;
                    value = i;
                  }
                ]
              else
                [ ]
            ) (builtins.genList (i: i) (length def.tieSet.order))
          )
        else
          { };
      rankOfScope =
        s:
        if builtins.isString s then
          tieRank.${builtins.unsafeDiscardStringContext s} or null
        else
          indexOf def.tieSet.order s;

      # 7 — the tie-set disposition.
      disposed = map (
        grp:
        if def.tieSet.arm == "union" then
          # The papers' own arm: the surviving-maximal set IS the answer, in walk order.
          grp
        else if def.tieSet.arm == "refuse" then
          (
            if length grp.visible > 1 then
              refuse "viewRelation" "channel ${renderSubject name} declares tieSet 'refuse' and the competition key ${builtins.toJSON grp.key} survives with ${toString (length grp.visible)} contributions, from scopes ${
                quote (map (c: c.scope) grp.visible)
              }; the declaration asked for exactly one"
            else
              grp
          )
        else
          # orderedFold — the surviving set is disposed by the DECLARED contribution order over
          # the contributing scopes. A list is invariant under presentation order by construction,
          # where a comparator over arrival position is not; and the order is TOTAL over the
          # survivors, so a scope it does not name is refused by name rather than sorted to an end
          # nobody declared.
          let
            unranked = filter (c: rankOfScope c.scope == null) grp.visible;
          in
          if unranked != [ ] then
            refuse "viewRelation" "channel ${renderSubject name} declares tieSet 'orderedFold' whose declared order (${quote def.tieSet.order}) does not rank the contributing scope '${(head unranked).scope}'; the order is total over the surviving set"
          else
            grp
            // {
              visible = sort (x: y: rankOfScope x.scope < rankOfScope y.scope) grp.visible;
            }
      ) competedCollapsed;

      surviving = concatMap (grp: grp.visible) disposed;
      shadowed = concatMap (grp: grp.shadowed) disposed;

      # 8 — dedup, with EVERY DROP A RECORD. The surface this replaces declared a dedup and
      # enumerated no drops, so an answer that came back short could not be told from a
      # contribution that was never made.
      dedupKey =
        c:
        if def.dedup.arm == "byDatum" then
          bucketAddress c.datum
        else if def.dedup.arm == "byKey" then
          def.dedup.keyOf c
        else
          null;
      deduped =
        if def.dedup.arm == "none" then
          {
            kept = surviving;
            dropped = [ ];
          }
        else
          # BY BUCKET, READ BACK IN WALK ORDER. Each survivor is tagged ONCE with its walk position,
          # its key and its bucket address; `builtins.groupBy` buckets them in one pass, keeping walk
          # order within a bucket. Per bucket, a fold keeps a candidate iff nothing KEPT BEFORE IT in
          # that bucket is `same`, and collapses it into the FIRST such kept element. `map` over the
          # tagged list then reads every decision back in walk order, so `kept` and `dropped` are
          # both in walk order. No accumulator is carried across the whole walk: a fold whose state
          # is `kept ++ [ c ]` or an attrset index `seen // { … }` copies that state on every step,
          # and both are quadratic in the group's size — on the one step whose whole purpose is to
          # make a large gather smaller.
          #
          # ★ THE ENCODING IS THE ADDRESS, NEVER THE DECISION. `idx` selects a BUCKET; what decides
          # survival is `same`, the relation the arm's own constructor declares — `byDatum` is
          # "structural equality on the datum itself" and `byKey` "a declared key", and in both SAME
          # means Nix `==`. Deciding on `builtins.toJSON` instead would record a drop asserting a
          # duplicate that does not exist: `toJSON` serialises an `outPath`/`__toString` attrset as
          # its string coercion, so `{ outPath = "X"; }` and `"X"` — Nix-distinct — encode alike.
          # The bucket scan is not the rescan rejected above for function-free data: bucket size is 1
          # for every such input that does not collide in the encoding, and those pay nothing extra.
          #
          # ★ FUNCTION-BEARING DATA COST Θ(b²), AND THAT IS A FLOOR. `bucketAddress` gives every
          # lambda one tag, so function-bearing survivors of one function-free skeleton share an
          # address and `same` is scanned pairwise within it: Θ(b²) comparisons for b such
          # survivors. No construction does better: the substrate has no function identity to
          # address by (`toJSON`, `toString` and `hashString` all reject a lambda), and deciding
          # duplicates with an equality test alone needs pairwise comparisons in the worst case
          # (element distinctness under an equality-only oracle). Measured step-8 increment over
          # `dedups.none` at 2000 / 4000 / 8000 such data: 0.61 s / 2.46 s / 11.1 s.
          #
          # ★ `==` OVER A LAMBDA IS CONSERVATIVE EQUALITY (Palmer 2024 §2.3): true only where the
          # lambdas are one binding (Nix compares by pointer first), false otherwise. A false only
          # keeps both, so every recorded drop stays licensed. A shared binding INSIDE a list or an
          # attrset collapses; a BARE lambda datum never does (`f == f` is false).
          #
          # ★ UNDER `byDatum`, `dropped.key` IS A BUCKET ADDRESS, NOT AN IDENTITY: two distinct
          # closures both read `[{"__lambda":null}]`. Do not key drops by it — ADR-0034 gives sealed
          # content no identity.
          #
          # ★ THE BOUND, stated where the construction is: `toJSON` is not a congruence for Nix
          # `==` (`1 == 1.0` is true while the encodings differ), so two data the declaration calls
          # the same can still land in different buckets and never meet. This decides SOUNDNESS —
          # every recorded drop is one the declaration licenses — and leaves COMPLETENESS exactly
          # as it was: a licensed collapse across encoding classes is still not made, and still not
          # recorded.
          #
          # ★ A COLLAPSE KEEPS ITS TWINS' DEPENDENCY EDGES (the quotient rule). `==` is
          # blind to string context, so `idx` is addressed by text (`attrKey`: an attribute name
          # cannot carry context), and the kept datum carries the union of its `==`-equal twins'
          # edges — a string by its context, which is Nix's own concatenation. A non-string datum
          # cannot carry the union, so under `byDatum` a collapse that would lose an edge is refused
          # by name. The edge walk stops where `bucketAddress` stops, at `__toString`, else
          # `outPath`, so a context held BESIDE a coercion is an edge it cannot read: under `byDatum`
          # any collapse holding a non-derivation coercible set with such siblings is refused by
          # name, whatever it carries, while a context beside a DERIVATION's `outPath` is dropped
          # silently (a stated boundary). Under `byKey` the address walks the key, never the datum, so
          # the union reaches a STRING kept datum only, and only its `==` twins: a collapse of
          # unequal data drops the whole datum, as declared, and a non-string datum's twins are
          # never forced or walked, so its collapse is silent exactly as before the rule — the
          # declared boundary (ADR-0025 item 1 exception, README "Dedup and string context") that
          # carrying every datum's edges retires. Nor is the KEPT datum forced by the collapse: under `byKey` the
          # union is the kept record's `datum` field, computed when the datum is read, so a record
          # read without its datum reads as it did before the rule. The rule itself is
          # `enums.absorb`, which the set union reaches with string twins only. Carrying every datum's edges
          # replaces it with the general quotient.
          #
          # ★ ADMISSION OF A NON-STRING COLLAPSE DEPENDS ON WALK ORDER, by construction: the
          # walk-first datum is the one kept, and the collapse is refused iff it lacks an edge of a
          # twin. A list holding a context-carrying string, walked before its context-free `==`
          # twin, is a value, and the reverse order is refused; wherever both orders admit, the
          # kept edges are equal. A reorder that flips a refusal is not a bug.
          let
            tagged = builtins.genList (
              i:
              let
                c = builtins.elemAt surviving i;
                k = dedupKey c;
              in
              {
                inherit i c k;
                idx = attrKey (bucketAddress k);
              }
            ) (length surviving);
            same = t: s: if def.dedup.arm == "byDatum" then t.c.datum == s.c.datum else t.k == s.k;
            keptIn = builtins.mapAttrs (
              _: foldl' (acc: t: if builtins.any (same t) acc then acc else acc ++ [ t ]) [ ]
            ) (builtins.groupBy (t: t.idx) tagged);
            decided = map (t: t // { matches = filter (s: s.i < t.i && same t s) keptIn.${t.idx}; }) tagged;
            keptTagged = filter (t: t.matches == [ ]) decided;
            absorbed = builtins.groupBy (t: toString (head t.matches).i) (filter (t: t.matches != [ ]) decided);
            quotientOf =
              t:
              let
                datum = t.c.datum;
                twins = map (s: s.c.datum) (
                  filter (s: def.dedup.arm == "byDatum" || (builtins.isString datum && s.c.datum == datum)) (
                    absorbed.${toString t.i} or [ ]
                  )
                );
                d = enums.absorb {
                  fn = "gen-view.viewRelation";
                  subject = "channel ${renderSubject name}";
                  at = " at scope ${renderSubject t.c.scope}";
                } datum twins;
              in
              if def.dedup.arm == "byKey" then
                if absorbed ? ${toString t.i} then t.c // { datum = d; } else t.c
              else if twins == [ ] then
                t.c
              else
                builtins.seq d (t.c // { datum = d; });
            quotients = builtins.listToAttrs (
              map (t: {
                name = toString t.i;
                value = quotientOf t;
              }) keptTagged
            );
          in
          {
            kept = map (t: quotients.${toString t.i}) keptTagged;
            dropped = map (t: {
              contribution = t.c;
              collapsedInto = quotients.${toString (head t.matches).i};
              policy = def.dedup.arm;
              key = t.k;
            }) (filter (t: t.matches != [ ]) decided);
          };

      # 9 — the fold, over the list AS IT STANDS: balanced bracketing under the declared
      # associativity, the list's order still the authority; no sort, no dedup by rank, no reorder.
      value = enums.foldCombine def.combine def.empty (map (c: c.datum) deduped.kept);

      # The boundary diagnostic, MATERIALIZED AS DATA AND CARRIED INSIDE THE RESULT. A side channel
      # a consumer may ignore is exactly the fail-open shape that "boundary as a query property the
      # query may omit" was refused for; silence must not become access at the diagnostic either.
      withheld = concatMap (
        scope:
        map (w: {
          inherit scope;
          inherit (w) label target marks;
        }) ((if inbound then inboundRec else outbound).withheld scope)
      ) g.scopes;
    in
    builtins.seq (marksOf.checked a.marks) (
      decided [ def g markOrder ] {
        __element = "viewRelation";
        name = name;
        definition = def;
        graph = g;
        inherit value shadowed withheld;
        contributions = deduped.kept;
        inherit (deduped) dropped;
      }
    );
in
{
  inherit viewRelation groupsInWalkOrder indexOf;
}
