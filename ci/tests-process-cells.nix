# THE PER-PROCESS CELLS — one evaluation per process, so the evaluator's own counters
# (`NIX_SHOW_STATS`) describe exactly one fixture. Read by `tests-process.nix`.
#
# The libraries are wired through their standalone entries with every dependency passed as a
# formal, so no entry fetches. `libSrc` is the runner's seam: a control arm evaluates the SAME
# fixture against a patched copy of `lib/`.
#
#   includes-<R>      a reader over R roles of 10 features each out of 80, every fourth feature over
#                     two of 8 bases; one datum per feature and base
#   beaten-<R>        includes-<R>, where the reader also lists every feature itself, after the roles, and
#                     every other role holds a datum that hides what is behind it: a feature such a role
#                     lists first is visible, and its first class of scope and state is beaten
#   diamonds-<k>-<d>  k stacked diamonds, d data at the last join and none elsewhere, so no route is
#                     beaten early: the hard case for sharing
#   dense-<k>         the same diamonds with one datum at every scope, and `shadowed` read in place of
#                     the visible records
#   line-<L>          a line of L scopes, then six dense diamonds, `shadowed` read: every route shares
#                     the line, and one ends at each of its scopes
#   bare-<L>          the same with no datum on the line or at the reader, so no route parts on it
#   open-<k>          k joins, each reached from the last in one step and by two routes of two, a datum
#                     at each, nothing hidden and two path-language states: every route is visible
{
  arm,
  libSrc,
  preludeSrc,
  graphSrc,
  identitySrc,
  algebraSrc,
  scopeSrc,
}:
let
  prelude = import preludeSrc { };
  graph = import graphSrc { inherit prelude; };
  scope = import scopeSrc {
    inherit prelude graph;
    identity = import identitySrc { };
    algebra = import algebraSrc { };
  };
  view = import libSrc { inherit prelude graph; };

  parts = builtins.filter builtins.isString (builtins.split "-" arm);
  sizeAt = i: builtins.fromJSON (builtins.elemAt parts i);
  range = builtins.genList (i: i);
  s = toString;
  mod = a: b: a - (a / b) * b;
  edge = from: to: { inherit from to; };

  shapes = {
    includes =
      let
        roles = range (sizeAt 1);
      in
      {
        edges =
          map (i: edge "r" "role${s i}") roles
          ++ builtins.concatMap (
            i: map (j: edge "role${s i}" "f${s (mod (i * 7 + j * 5) 80)}") (range 10)
          ) roles
          ++ builtins.concatMap (q: [
            (edge "f${s (4 * q)}" "b${s (mod q 8)}")
            (edge "f${s (4 * q)}" "b${s (mod (q + 3) 8)}")
          ]) (range 20);
        data = map (i: "f${s i}") (range 80) ++ map (i: "b${s i}") (range 8);
      };
    beaten = {
      edges = shapes.includes.edges ++ map (i: edge "r" "f${s i}") (range 80);
      data = shapes.includes.data ++ map (i: "role${s (2 * i)}") (range (sizeAt 1 / 2));
    };
    diamonds =
      let
        depth = sizeAt 1;
        join = i: if i == 0 then "r" else "j${s i}";
      in
      {
        edges = builtins.concatMap (i: [
          (edge (join i) "x${s i}")
          (edge (join i) "y${s i}")
          (edge "x${s i}" (join (i + 1)))
          (edge "y${s i}" (join (i + 1)))
        ]) (range depth);
        data = map (_: join depth) (range (sizeAt 2));
      };
    dense = {
      inherit (shapes.diamonds) edges;
      data = [
        "r"
      ]
      ++ builtins.concatMap (i: [
        "x${s i}"
        "y${s i}"
        "j${s (i + 1)}"
      ]) (range (sizeAt 1));
    };
    line =
      let
        long = sizeAt 1;
        at = i: if i == 0 then "r" else "l${s i}";
        join = i: if i == 0 then at long else "j${s i}";
      in
      {
        edges =
          map (i: edge (at i) (at (i + 1))) (range long)
          ++ builtins.concatMap (i: [
            (edge (join i) "x${s i}")
            (edge (join i) "y${s i}")
            (edge "x${s i}" (join (i + 1)))
            (edge "y${s i}" (join (i + 1)))
          ]) (range 6);
        data =
          map at (range (long + 1))
          ++ builtins.concatMap (i: [
            "x${s i}"
            "y${s i}"
            (join (i + 1))
          ]) (range 6);
      };
    bare = {
      inherit (shapes.line) edges;
      data = builtins.filter (x: x != "r" && builtins.substring 0 1 x != "l") shapes.line.data;
    };
    open =
      let
        join = i: if i == 0 then "r" else "j${s i}";
      in
      {
        edges = shapes.diamonds.edges ++ map (i: edge (join i) (join (i + 1))) (range (sizeAt 1));
        data = map (i: join (i + 1)) (range (sizeAt 1));
      };
  };
  kind = builtins.head parts;
  shape = shapes.${kind};
  out = builtins.groupBy (e: e.from) shape.edges;

  letters = [ "a" ];
  admission = scope.wellFormed {
    alphabet = letters;
    expression =
      {
        open = "(a a)* a?";
        beaten = "a a? a?";
      }
      .${kind} or "a*";
  };
  orderAt =
    endOfPath:
    scope.labelOrder {
      alphabet = letters;
      layers = [ letters ];
      inherit endOfPath;
    };
  order = orderAt (if kind == "open" then 0 else -1);
  # Every field of every record is forced: a list whose records are never read leaves the choice of
  # the nearest route out of the count.
  read =
    r:
    let
      records =
        if kind == "dense" || kind == "line" || kind == "bare" then r.shadowed else r.contributions;
    in
    builtins.deepSeq records (builtins.length records);
in
read (
  view.viewRelation {
    engine = scope;
    marks = _: [ ];
    orderMark = orderAt 0;
    definition = view.compositions.movement {
      channel = "k";
      relation = "rel";
      root = "r";
      direction = "outbound";
      inherit admission order;
      wellFormed = _: true;
      tieSet = view.tieSets.union;
      empty = [ ];
      combine = view.combines.listAppend;
      dedup = view.dedups.none;
    };
    graph = view.scopeGraph {
      carrier = view.carrier {
        labels = view.edgeLabels { inherit letters; };
        relations = view.relations { names = [ "rel" ]; };
        relatumLabels = view.relatumLabels { names = [ ]; };
        labelWellFormedness = admission;
        labelOrder = order;
        dataOrder = view.dataOrder {
          channel = "k";
          keyOf = _: "k";
        };
      };
      scopes = prelude.unique ([ "r" ] ++ map (e: e.to) shape.edges);
      edges.a = id: map (e: e.to) (out.${id} or [ ]);
      data = map (x: {
        scope = x;
        relation = "rel";
        datum = [ x ];
      }) shape.data;
    };
  }
)
