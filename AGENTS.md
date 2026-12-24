# gen-view — agent cheatsheet

> **Library class: provisional.** Deletion requires only the named successor plan to fire, not a fresh domain argument; a usage count remains inadmissible, though unneeded once the plan lands.

## Scope

The substrate's **derived-view constructor**. A view definition is plain data; a view relation is
the named result of materializing it over a scope graph. Registry, topology, channel, role and
movement are **one construction** at **three key shapes** — five names, one `define`, and two pairs
that deliberately coincide (`movement` ≡ `channel`; `registry` ≡ `role` modulo the caller's field
name). Do not "differentiate" them to make a tidier claim true.

Two inputs: `gen-prelude` and `gen-graph`. `lib` is a function of both.

> ★★ **THE LIBRARY NAME IS TEMPORARY; THE CONSTRUCT NAMES ARE NOT.** `gen-view` is a way-station —
> its constructs fold into a consolidated library later and become a **sublibrary** of a larger
> domain library. The container dissolves; the constructs descend into a namespace and persist. So
> **construct boundaries carry the design weight** and every construct name is grounded at a
> primary. Do not treat this container as a stable home, and do not weaken a construct name on the
> grounds that the library is provisional.

## Not this library's job

| Need                                                                                         | Owner                                                                                                                                                               |
| -------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Answering questions about structures without building or holding them                        | `gen-select` — its signature is that it never builds or holds. This library **builds and holds** a materialized result; folding either into the other is misscoping |
| The labelled walk, the Brzozowski derivative kernel, the boundary accessor, Kahn's algorithm | `gen-graph`. This library **composes** them and reimplements none of them                                                                                           |
| The ordered contribution fold's shipped shape                                                | `gen-scope.foldContributions` states the law in its own header. This library **re-derives the shape**, never the implementation                                     |
| Minting an identity                                                                          | `gen-identity`. Nothing here mints                                                                                                                                  |

## What this library INHERITED, and from where

**Most of the surface below arrived by RETIREMENT, not by original construction here.** It is
recorded because the sheet is where a reader asks where the trace cluster came from, and a construct with
no provenance reads as this library's invention — which loses both the ruling that put it here and
the archived original a comparison can still be run against. Both source repositories are
**orphaned for reference** under ADR-0031 §3's F3 pattern — marked, never cut, so every export named
below still evaluates there. **Bind the names in this column; route no work to those repositories.**

| What arrived                                                                                                    | From                                                                                                                        | Where it lives here                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        |
| --------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| The content-movement contract — the `(S,T,P,M)` edge algebra, edge-set derivation, Kahn-ordered materialization | `gen-edge`, archived. ADR-0010 §3, which gained `gen-view` as its **fourth destination** on 2026-08-20                      | **Twelve of that library's eighteen exports name a construct here.** `edge` **splits** across `viewDefinition`'s `root`/`direction`/`admission`/`channel` and `placement.place`; `modes` → `placement.modes`; `targets` → `placement.targets`; `defaultFold` → `compositions.movement` + `placement.place`; `edgesFor` → `viewDefinition.root` → `viewRelation`'s contributions; `toposort` **splits** into `accumulatorRelation` (the relation) + `accumulatorOrder` (gen-graph's Kahn arm, reached by name); `materialize` → `viewRelation`'s value + `placement.place` + `orderedFoldOf`; `project` dial by dial → `relationLookup` · `dedups` · `viewRelation`'s `marks` · `scopeGraph.scopes`; `readsOf` and `writesOf` keep their names; `setAttrByPath` was published here as `placement.setAttrByPath` and **retired to gen-prelude** by the 2026-08-27 ruling, so gen-edge's binding-level retirement pointer now resolves there rather than here |
| Scoped channels and the dataflow algebra — map/filter/fold/scan/route/tee, provenance                           | `gen-pipe`, archived. The same ADR-0010 §3 ruling, on the same day                                                          | **Twelve of that library's seventeen exports name a construct here** — `channel` → `compositions.channel`, the deriving operators → `transform`, `provenanceOf`/`traceOf` → the oracle cluster below. ★ `sel` did **not** come here: it retired into `gen-select`, which consumers now bind directly                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       |
| The parity-oracle cluster — `trace` `traceEntryOf` `renderTrace` `renderEntry` `edgeSortKey`                    | `gen-edge`. It retired **last**, after movement AC-7 ran, because it was the instrument validating the spec that retired it | The same names. A sixth, `hashTrace`, landed here at `6536ee9` and was removed under ADR-0034: topologies compare by the trace's canonical JSON image. ★ AC-7's verdict **re-scoped** the instrument rather than ratifying it: the frozen edge trace `E` is topology evidence, **not acceptance authority**, because the run measured two executions with different answers sharing a byte-equal fingerprint. Do not cite `E` as an acceptance oracle                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |

★ **WHAT DID NOT ARRIVE — read this before assuming an inheritance covers a case.** Five surfaces are
**HELD** at the retiring libraries: no construct here holds them, and minting one is a design
decision rather than a lookup. From gen-edge — `sources.synthesize` and `sources.rewalk` (this
library carries **no source-arm vocabulary**; `rewalk` is live in den v1, where three parity gates
use it) and `project`'s `classInject` dial. From gen-pipe — `contribute`, ruled to a producer
declaration no document defines, and `deferred`, assigned to the eval-boundary crossing that the
landed crossing does not carry. Separately, gen-pipe's `join` retired as a **caller-side
composition** — no single construct here performs the fan-in — and `consume` **split**, its
class-discipline half ruled to a delivery-class realization surface not yet extracted.

## The published surface, by layer

**Root entry.** Entry: `inputs.gen-view.lib` (flake), or the root `default.nix` — a **function** of
`{ prelude, graph }`, per the gen root-file convention. Root `default.nix`'s
`wire ? { deps, resolve, lock }: import ./lib deps` formal is the seam that hands this exact substrate
attrset to `./lib` as `deps`, and it is also the only channel by which the shim publishes anything
outward — a formal is an INPUT channel and cannot carry a value out, so the lock-parameterised
`follows` resolver rides out on the same record. Overriding `wire` is how a cell reads the shim's
own formal-to-path map AND its own resolver, instead of restating either by hand; the `follows` rule
is therefore declared once in this repository, in `default.nix`. The unresolved defaults resolve
`prelude` and `graph` from `ci/flake.lock`, never the root `flake.lock` — and this repository's own
`ci/flake.lock` is the discriminating counter-case where `gen-prelude`'s node key equals its literal
label exactly, so a last-segment shortcut would read correctly here and hide behind this library's
own data; `ci/tests/entry.nix`'s hermetic fixture is what actually catches that class of bug.

**Raw calculus** (the five): `edgeLabels` `dataOrder` `relations` are named exports; E and < are
gen-scope's `wellFormed` and `labelOrder`, taken as element values by tag, because the calculus that
walks them builds them — plus `relatumLabels`, `carrier`, `scopeGraph`,
`relationEntries`, `relationLookup`, and `carrierElements` as the checkable enumeration of the five
(their tags, each a constructor here or in gen-scope).

★★ **`viewRelation` LIFTS THE GRAPH INTO THE CALCULUS AND WALKS IT THERE**. It
requires `engine` (gen-scope): the scopes become an evaluated scope, the letter `parent` its
containment (a function — a scope with two `parent` targets is refused at the lift by name),
`imports` its import relation, every other letter `l` an `edges-l` attribute reading the graph's
checked accessor, and `marks` the scope's own. The walk is `resolve`'s `witnesses`, the alphabet
handed over sorted because L is a set here; `shadowed` keys its records on the answer's `state`;
visibility and `orders` assume nothing about the order of the engine's answers (every shared step is
compared with every route), while the listing sequence and the choice between equally near routes
follow it; outbound
`withheld` is the record's, so it names what the walk considered. The **inbound** arm is the same
`resolve` over the same lift with `direction = "inbound"` (U2e, ADR-0024): `parent`'s converse steps
to the scopes a scope contains, D9 refuses a parent cycle the walk reads, and inbound `withheld` is
walk-scoped as outbound's is.

★★ **`relatumLabels` IS A PUBLISHED CONSTRUCTOR AND IS NOT A SIXTH CARRIER ELEMENT** — do not read
`carrierElements` as the whole raw layer, and do not "complete" the enumeration by adding it. `Λ` is
the **relatum-role population**: a binding is a reified relation whose incident edges reach the edge
set carrying the roles its relata play, so the population is real and has to be declarable. It
**indexes nothing in the carrier** — admission is indexed by the binding's kind, the relation `r`,
never by a role label — which is why `carrierElements` stays five while the export count does not.

- **Required, not optional.** `carrier` refuses without it by name; a graph with no reified bindings
  says so by declaring `relatumLabels { names = [ ]; }`. An empty `Λ` is lawful where an empty `R` is
  refused — `R` empty means (NR-Rel) reaches no datum at all, `Λ` empty is the commonest graph.
- **Λ-labelled edges are HELD AND NOT WALKED.** `Λ ∩ L = ∅` and `wellFormed` refuses every
  literal outside `L`, so the derivative of any admission expression with respect to a role label is
  the empty state and the walk prunes there. The inertness is structural, not promised.
- **The classification of an edge label is total over three populations**, `L` · `R` · `Λ`:
  `scopeGraph` refuses a label in none of them, and `carrier` enforces all three disjointness pairs
  separately, each with its own refusal.

**Declaration**: `viewDefinition`, `definitionFields`, `compositionFields`, and the closed
enumerations `combines` `tieSets` `dedups` `directions` (with `combineArms` `tieSetArms`
`dedupArms`).

**Materialization**: `viewRelation`.

★★ **There is NO arrival-mode family, and do not reintroduce one.** `scopeGraph.data` is a PLAIN
COMPONENT — a list of `{ scope; relation; datum; }` — so **no traversal can change which datums are
in the component or where they are filed**, and there is nothing for the substrate to discriminate.
An earlier revision made `data` a function of the graph and then invented
`arrivalMode`/`authoredAt`/`emittedAt`/`severedAt` to catch what that let through; the owner
withdrew the divergence and the family retired with it. R17 is satisfied by the component shape:
authoring into the component IS the declaration.

★★★ **SCOPE THAT CLAIM WHEN YOU RESTATE IT — "walk-dependence is unsayable" is FALSE and was struck.**
Measured: `scopeGraph` forces `scope` and `relation` but never `datum`, and `edges` is readable
without `data`, so a caller can bind the graph and read it from inside a
datum. MEMBERSHIP and FILING are closed (both give infinite recursion, loudly); a datum's **VALUE**
is not, and it participates conditionally on graph shape. **That door is lawful and stays open:** a
datum's value is the author's and is not analysed — computing one IS authoring it, which is ADR-0024
arm F's explicit declaration. The defect arm F names is mechanical re-emission by the SUBSTRATE, and
the substrate performs one gather and consults no accessor. Do not "fix" the open door; do not
widen the claim back.

**Accumulator + ordering**: `readsOf` `writesOf` `unit` `accumulatorRelation` `accumulatorOrder`
`orderedFoldOf` `cell`.

**A second, unrelated door on the same file**: `boundedWellDefinedSchedule` (ADR-0008 §3) — Vogt's
`bounded well-defined` (Definition 3.14) as a query over `gen-graph`'s CONTRACTED declared
relation. Theorem 3.2 carries THREE conjuncts — completeness, no cycle under EDDP, and a
once-per-path non-terminal bound; ADR-0008 §3 rules the gate takes the first two and omits
finiteness, at Vogt's own stated price: "Finite expansion of the structure tree, however, is no
longer guaranteed." ★ THIS CONSTRUCT COMPUTES THE SECOND CONJUNCT ONLY. `equations` is accepted,
required and returned so a caller can pair the schedule with the equations it was built from, but
no field of it is read by this construct, so completeness is neither checked nor assumed here;
whether it holds by construction elsewhere in gen, or is owed to a later construct, is not decided
by this file. ★ **It returns `{ equations; }` or refuses, and nothing else**: the declared relation
carries every declared production's candidate edges, on or off, so a partition, order or edge
accessor over it would make an edge that resolved off observable (ADR-0019). An order over reached
structure is taken at the materialized-projection door (`accumulatorOrder`). Its input type is materialized at **construction**, not by a materialized-projection door:
`gen-graph.mkDeclaredEdges`'s own `deepSeq`-forcing is the guarantee, and this construct owes it
nothing else — except containment: `nodes` must name every endpoint of the declared relation it is
handed, checked from the contracted value alone and refused BY NAME when it does not. A refusal
here is `admitsCycle` (Sloane 2009 iterate-to-fixpoint) declining a declared cycle, or `nodes`
missing an endpoint, or `admitsCycle` itself not being a function or having a set pattern
(`destructures`), or `admitsCycle` returning a
non-bool for some node — ★ **and that list is NOT EXHAUSTIVE**: `declaredDependencies` is refused
nominally, `fields` refuses a missing or unknown field, and `strings` refuses four further shapes
of `nodes`. The enumeration that IS exhaustive is the library's own — the `refuse` calls in
`lib/ordering.nix` and the cells in `ci/tests-error.nix` — and a closed list restated here goes
stale silently, the same way the suite fraction quoted further down did. ★ **A refusal is not
evidence of ill-definedness**, only that this construct did not admit the schedule, and it does not
imply the
schedule this construct refuses cannot be evaluated by something else (Knuth 1968, MST 2(2)
127-145, cited for the ⟸ reduction only, never ⟺; Knuth 1971, MST 5(1) 95-96, cited as the negative
that this construct does not implement — no productions, one declared graph, condensed once).

**Families beside the declaration**: `placement` · `transform`.

**Reference resolution**: `referenceResolution`, with `referenceResolutionFields` as the checkable
enumeration of its eight. A **defining query** whose compute is **TOTAL DELEGATION** to an injected
query authority. The term is the primary's own — Néron et al. 2015 names *"reference resolution"* as
a **rule of the resolution calculus** (Fig. 3 rule (X), and rule (X′) of Fig. 19). It is **not**
`referenceAttribute`: Hedin 2000's reference attribute takes *"the (unique) identity of the denoted
node"* as its value, where this construct's value is the caller's **projection of the resolved
node's datum** — so that term would be true at the source and false here.

★★ **THE AUTHORITY IS A FIELD, AND THAT IS WHAT KEEPS THIS LIBRARY EVALUATOR-FREE.** `engine` is
injected into the constructor, so `lib/` acquires no evaluator and `flake.nix` no edge onto one —
gen-scope is a **ci-only** input, on the same terms as nixpkgs, and
`ci/tests/reference.nix` asserts that absence over `lib/`'s own source with a positive control
rather than leaving it to prose. Do not "simplify" by importing the authority.

★★★ **THERE IS NO `codomain` FIELD AND DO NOT ADD ONE.** A literal such as `codomain = "atMostOne"`
would be a constant *here* about a fact owned *there*, and **a refusal is not a cardinality**:
D < I < P orders the three **sorts**; **nothing orders candidates among the imports.** The
delegate **refuses** a multi-candidate import set by name — an import set contributed by more than
one distinct node is an ambiguity (Neron 2015 §2.2, Duplicate Declarations) — so a successful
resolution comes from exactly one contributing declaration. Pinned by
`reference.test-a-multi-candidate-import-set-is-refused-by-the-authority`, whose attrset-valued and
list-valued arms are caught separately and each expect a **refusal**; `referenceResolution` inherits
it by total delegation and neither authors nor swallows it. The refusal fires inside the delegate's
closure, so no constructor here can derive it and no construction-time check can know it; it is
**pointed at**, never re-spelled.

★ **The relation is NOT declared here**, though `viewDefinition` requires one: the only honest
source for the name is the delegate's traversal vocabulary, which is a private module there, so a
`relation` field would be an **unchecked** re-spelling — the drift shape this ecosystem has closed
twice. And **`wellFormed` and `project` are two fields because the defining query has two
operators**; fusing them back into one predicate makes `null` mean both *"not a binding here"* and
*"the value"*, which is the defect `requireNonNull` refuses.

**The reverse view**: `neededBy`, with `neededByFields` as the checkable enumeration of its **six**
— `engine` `name` `wellFormed` `project` `marks` `transitive`. Same file, same injected authority, other
direction: **the projection of the datum at each node that IMPORTS an id, among those the predicate
admits**, one hop or to the reverse-import closure as `transitive` declares. The name is the
owner's, ruled as the stated inverse of `includes`. It is **not a base relation** — it is a
rule-defined relation made to appear as one (Manchanda & Warren, printed 381), which is what makes
it a **view** rather than an inverted lookup.

★★★ **IT IS A SECOND CONSTRUCT AND NOT A `direction` FIELD ON THE ONE ABOVE. DO NOT MERGE THEM.**
The forward arm answers **one datum or REFUSES** — the delegate throws on a candidate set nothing
orders — where this one **GATHERS** a multi-contributor set with no refusal at all. One field would
select **opposite dispositions of a different shape**, which is a semantics chosen by a field value
and unstatable as one defining query. `viewRelation`'s own `direction` is the **confirming case,
not the counter-example**: there both arms share shape and share discipline, and the field touches
exactly one step of one pipeline. ★ Nor is it a second access path to
`viewRelation { direction = "inbound"; }`: that walks a **held graph** from a **declared root** and
holds a walk, a competition, a tie-set and a dedup; this reaches the **evaluator's live node set**
from the id handed `compute` **at force time** and holds none of them.

★★ **ONE OPERATOR, BOTH DIRECTIONS.** Both constructs require the authority's `resolve`:
this one walks it `direction = "inbound"`, the converse taken after the marks are
applied at the AUTHORED source (ADR-0024), so the two constructs share one engine check.
`refusals.test-an-engine-publishing-no-queryreverse-refuses` carries it.

★★ **`transitive` IS NOT `transitiveImports`.** It names the converse's well-formedness, `imports`
or `imports imports*`, and the closed field set refuses the forward spelling by name.

★ **NO ORDER AND NO `dedup` FIELD, and the duplicate is ASSERTED rather than tolerated.** The
delegate neither sorts nor deduplicates: a node reachable along two reverse paths **contributes
twice**, because a reverse gather counts contributions. `reference.test-the-transitive-arm-is-declared-and-changes-the-answer`
expects `[ "w1" "w2" "m" "w1" ]`, so a construct that deduplicated here — performing a fold the
delegate owns — fails it.

★ **AN EMPTY GATHER IS THE ORDINARY CASE AND MUST NEVER BE A REFUSAL.** Most nodes have no
importers. This is why the refusal sweep needs a **populated** positive control: without one it
cannot tell a refusal from a node that legitimately gathered nothing.

★★ **`marks` IS REQUIRED ON BOTH, AND IT IS THE QUERY'S `bound`** (owner-ruled 2026-09-25,
ADR-0026's floor reaches injected-authority constructs). "No marks" is `_: [ ]`
written down. The authority's `resolve` is handed it as `bound`, and classifies the `imports` edge and
the node record's `parent` at the node the edge leaves; a withheld edge is absent, and the record's
`withheld` names its marks. `bound` only narrows: the scope's own floor is never reachable from the
query. `neededBy` uses **the
same forward bound** — an edge is withheld by the **importer's** marks — so it stays the inverse of
what `referenceResolution` reads; `reference.test-neededby-is-the-inverse-of-what-referenceresolution-reads`
pins the target-side reading red. σ and π are the `dataFilter`, read off the node record. The contract
checks are `refusal.nix`'s `marksContract`, one statement shared with `viewRelation`; `withheld` is
a record accessor (`self → id → [ … ]`), not inside `compute`'s value, because the consumer reads
that value as its datum.

★ **`nodeLabel` AND `requireNonNull` ARE AT MODULE SCOPE AND SHARED.** The null-projection guard
states **one** fact about **one** authority — that it reads `null` as NO BINDING HERE, true of both
its operators — so it has one statement, parameterised on `site` and `resultName`. Do not copy it
into a per-construct `let`, and do not relax
`reference-refusals.test-a-null-projection-names-the-result-and-the-node`: that cell **predates**
the reverse construct and pins the forward message by regex, so editing it to make a change pass
has **moved the oracle rather than met it**.

**Oracle cluster**: `trace` `traceEntryOf` `renderTrace` `renderEntry` `edgeSortKey`.

**Head positions**: Required `marks` on structural scopes travel with the lifted graph and combine with caller marks in `viewRelation` (ADR-0026). `headPositions` and `joinedTrace` (README, *Head positions and the joined trace*). A head letter is ranked at the HEAD of every word, never the tail: the visibility order decides at the first differing position, so a tail-placed rank is never read and refuses nothing. `heads` is an ordered list (a rank tie has no spelling), and a head letter that is also a structural letter is refused by name. `joinedTrace` returns `joined`, `unset` and `unaccounted`; an unaccounted moved record is recorded, never refused.

★ **Compare topologies by the canonical trace image, `builtins.toJSON (trace args)`, never by `edgeSortKey`.** The key is a
**projection**: it leaves out the witness distance and word, so two structurally distinct entries
render one key — it is **not preimage-injective**, and anything keyed on it mints one value for
such a pair. (Its components are self-delimiting: `targetKey`, `pathKey`, `sourceKey` and `cell`
are each the JSON of their name tuple, so a name carrying a separator no longer shifts a
boundary.) The image is the canonical JSON of the trace,
where every component sits under its own name; entries that collide on the key still separate there.
The collision only degrades `trace`'s **primary** order to a tie, which the canonical-JSON secondary
resolves.

★ **Over a hand-built entry the two display routes split**: `edgeSortKey`
**refuses by name** any field it reads that `traceEntryOf` would not have minted (absent, not a
record, an undeclared arm, or not a name), and `renderEntry` **discloses by type**
(`builtins.typeOf`: string, number and path as values, else `‹set›`/`‹lambda›`/… markers) and never
coerces or aborts over a value. Do not make `renderEntry` refuse, and do not make `edgeSortKey` render a
marker: a sort key must be injective, and a marker is shared by every value of its type.

**Compositions**: `compositions.{ movement, channel, registry, topology, role }`.

**`__` keys crossing the boundary** (R12 stated contracts; the census that reads these lines takes the
first line of each):

- `__element` — writer the carrier constructors (`lib/carrier.nix` and its sibling element modules), reader `elementOf` (`lib/elements.nix`); also written by gen-scope for its calculus elements `wellFormed` and `labelOrder` (`lib/calculus.nix`) and by gen-bind for its own `peerRelation` kind (`lib/crossing-adapter-set.nix`); pinned by gen (`ci/surface-paths.nix`, the six `combines`, `dedups` and `tieSets` element paths):
  the carrier element's kind tag. A tag is a claim, not a proof: `elementOf` re-checks a shaped
  kind's structural fields; an unshaped kind is tag-tested only, and its fields are the owning
  library's to shape.

## Rules that will bite you

- **Nothing is defaulted.** Every field of a view definition is required, and so are `marks` and
  `orderMark` at the materialization — "no marks" is `_: [ ]` written down and "no order mark" is
  the one-layer order over L̂ written down. If you are about to add a default, the answer is a
  refusal instead.
- **The order mark is an ARGUMENT of `viewRelation`, never a field of the definition**, and that is
  the whole of what it buys: a mark the query SETS is a mark the query can set to the identity and
  decline. The effective order at the competition is the lexicographic product of the mark with the
  definition's own `order`, **mark outer**, and it flattens back onto one ordinary `labelOrder` — so
  `pathPrecedes` is untouched and there is no pair-keyed comparator at step 6.
  `ci/tests/order-mark.nix` and `testsError.order-mark-refusals` are its oracle.
- **The order mark's alphabet check is the SEAM's OWN and is inherited from nothing.**
  `viewDefinition`'s *"one definition has one L"* and `carrier`'s *"one carrier has one L"* are both
  **intra-object**; `viewRelation` is where a mark authored elsewhere meets the declaration's order,
  and measured before the check existed, a definition and a graph over disjoint alphabets composed
  and answered silently there. Cite `lib/definition.nix`'s check as the **pattern**, never as the
  enforcer.
- **The competition key and the distance rule are mandatory** for measured reasons: a per-node key
  default makes competition vacuous, and a defaulted distance rule is a semantics nobody wrote.
- **`L` is structural-only.** Content lives in `R` and is reached at the path's end. An admission
  expression naming a relation is refused at construction.
- **The label order is total over the alphabet.** An unranked letter is refused by name rather than
  taking a bottom rank nobody declared. `layers` is a list of ranks, so two letters can be
  incomparable — that is how "no specificity" is said.
- **No identifier may be named `materialize`.** The act has no term at any archived primary;
  `viewDefinition` and `viewRelation` do (Manchanda & Warren, printed 381), and the update-versus-
  maintenance narrowing travels with that citation everywhere it appears.
- **The fold may not reorder or dedup by rank.** No sorted-answer-set fold is a successor to it:
  such a fold (the retired `gen-graph.queryFold`) wants a commutative-idempotent monoid.
- **The ordering door must never accept the raw labelled-edge accessor.** The input type is the
  stratification, and relaxing it reads like a query-surface change while being a semantics change
  that does not throw.

## Tests

<!-- gen-citations:begin -->

```
nix develop ./ci --command ci                # the suite, guarded
nix develop ./ci --command ci --tests-error  # cells whose subject is an error MESSAGE, guarded
nix develop ./ci --command ci --tests-process  # the counted cells, one evaluator process each
nix-unit --flake ./ci#tests                  # the suite, unguarded
nix-unit --flake ./ci#testsError             # the error cells, unguarded
```

`ci` refuses when anything under a declared read root is unknown to git — any extension or name,
`_`-prefixed included — and the remedy is `git add` or a move. The bare `nix-unit` and
`nix flake check` forms are unguarded: they read a git-filtered copy of the tree, so an untracked
cell is silently absent and the run stays green.

All three planes need running. The process plane pins what the competition costs: a count is a
verdict only for the evaluator that computed it, so it runs outside the sandbox
(`ci/tests-process.nix`). Error-message cells cannot live in `flake.tests`: the batch asserter behind
`checks.default` forces every `expr` unconditionally, so a throwing `expr` crashes that gate rather
than failing it. `ci/tests-error.nix` sits outside `./tests` **structurally**, not by convention.

`ci/fixture.nix` is the shared fixture — one carrier, one scope graph, one declaration — and lives
outside `./tests` so `import-tree` does not read it as a suite. Build variants with
`f.mkDefinition { <one field> = …; }` so a fixture and its mutant differ in exactly one respect.

★ **Two Nix lambdas are never equal, not even against themselves** (measured: `{ v = d.f; } == { v = d.f; }` reads false for one and the same attribute). Comparisons over constructed values must
exclude raw-function fields and check those by name. Element attrsets compare fine when both sides
hold the same constructed element.

<!-- gen-citations:end -->

## Drift check

From the repository root:

```sh
nix eval --json .#lib --apply builtins.attrNames
```

Current output (verbatim):

```json
["accumulatorOrder","accumulatorRelation","boundedWellDefinedSchedule","carrier","carrierElements","cell","combineArms","combines","compositionFields","compositions","dataOrder","dedupArms","dedups","definitionFields","directions","edgeLabels","edgeSortKey","headPositions","joinedTrace","neededBy","neededByFields","orderedFoldOf","placement","readsOf","referenceResolution","referenceResolutionFields","relationEntries","relationLookup","relations","relatumLabels","renderEntry","renderTrace","scopeGraph","tieSetArms","tieSets","trace","traceEntryOf","transform","unit","viewDefinition","viewRelation","writesOf"]
```

The command observes **export names only**. The layering above is a reading of that one list, not a
second thing this check measures: a rename inside a closed enumeration (`combines`, `tieSets`,
`dedups`, `directions`) leaves it unmoved.

★ This JSON block sits **below** `<!-- gen-citations:end -->`, so `gen-citations`'s awk-based
citation check does not read it and cannot catch it drifting. What binds this list to the real
export set is `ci/tests/surface.nix`'s `test-the-published-surface` cell, a pinned enumeration
checked on every `nix-unit --flake ./ci#tests` run — that is the check to update alongside this
block, not the citations tool.

★ **`nix flake check ./ci` alone does not read `testsError`, the same way it does not read this
block.** It prints `warning: unknown flake output 'testsError'` and quantifies `checks.default`
over `flake.tests` only, so a guard covered solely by an `expectedError` cell can regress to a red
`❌` **or** a red `☢️`, and `nix flake check` still reports `all checks passed!` (measured: neutering
`boundedWellDefinedSchedule`'s `admitsCycle` applied-result check reddens **these four `ci-error`
cells** — `test-admitsCycle-wrong-return-type-is-named` and `test-admitsCycle-wrong-arity-is-named`
as `❌ Expected error type 'ThrownError', while 'TypeError' was thrown`, and the two acyclic-fixture
cells `test-admitsCycle-wrong-return-type-is-named-on-an-acyclic-relation` and
`test-admitsCycle-ill-typed-on-a-later-node-is-named` as `☢️ Expected error, but no error was caught` — exit 1, while `nix flake check ./ci` exits **0** with `all checks passed!`). ★ **This
names the CELL SET and carries no fraction, deliberately.** A denominator moves whenever anyone adds
a cell anywhere in `testsError`, and the fraction that used to sit here went stale on three
consecutive commits — each time falsified by the very commit that wrote it. The cell set changes
only when this guard's coverage changes, which is what a reader is checking. The pre-commit hook wired to this repository is what actually
covers it — three entries, `ci` (`#tests`), `ci-error` (`#testsError`) and `treefmt` — so a CI lane
gating on `nix flake check` alone, without that hook or an equivalent
`nix-unit --flake ./ci#testsError` step, does not see these cells.
