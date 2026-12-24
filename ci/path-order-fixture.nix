# THE PATH-ORDER FIXTURE — small graphs written as an edge list, asked through the published
# `viewRelation`. Read by `ci/tests/path-order.nix` and by the error plane, and outside `./tests`
# for `fixture.nix`'s reason: a plain value module there would be read as a suite.
{ genView, genScope }:
let
  v = genView;

  edge = from: label: to: { inherit from label to; };

  # `ask { edges; data; … }` — `data` lists the scopes that hold a datum, one per occurrence, so a
  # scope named twice holds two data. The defaults are two tied letters with stopping first.
  # `reversed` stores every edge backwards and asks the inbound query: the same routes, walked
  # through the converse.
  ask =
    {
      edges,
      data,
      letters ? [
        "a"
        "b"
      ],
      layers ? [ letters ],
      endOfPath ? -1,
      markLayers ? [ letters ],
      markEndOfPath ? 0,
      engine ? genScope,
      expression ? "(${builtins.concatStringsSep "|" letters})*",
      reversed ? false,
      tieSet ? v.tieSets.union,
      distance ? null,
      keyOf ? _: "k",
      contentAt ? _ordinal: scope: scope,
    }:
    let
      stored =
        if reversed then
          map (e: {
            inherit (e) label;
            from = e.to;
            to = e.from;
          }) edges
        else
          edges;
      admission = genScope.wellFormed {
        alphabet = letters;
        inherit expression;
      };
      order = genScope.labelOrder {
        alphabet = letters;
        inherit layers endOfPath;
      };
      channel = v.dataOrder {
        channel = "k";
        inherit keyOf;
      };
    in
    v.viewRelation {
      inherit engine;
      marks = _: [ ];
      orderMark = genScope.labelOrder {
        alphabet = letters;
        layers = markLayers;
        endOfPath = markEndOfPath;
      };
      definition = v.viewDefinition {
        inherit
          channel
          admission
          order
          tieSet
          ;
        relation = "content";
        root = "r";
        direction = if reversed then "inbound" else "outbound";
        wellFormed = _: true;
        distance = if distance == null then s: s.distance + 1 else distance;
        empty = [ ];
        combine = v.combines.listAppend;
        dedup = v.dedups.none;
      };
      graph = v.scopeGraph {
        carrier = v.carrier {
          labels = v.edgeLabels { inherit letters; };
          relations = v.relations { names = [ "content" ]; };
          relatumLabels = v.relatumLabels { names = [ ]; };
          labelWellFormedness = admission;
          labelOrder = order;
          dataOrder = channel;
        };
        scopes = builtins.attrNames (
          builtins.listToAttrs (
            map
              (name: {
                inherit name;
                value = null;
              })
              (
                [ "r" ]
                ++ data
                ++ builtins.concatMap (e: [
                  e.from
                  e.to
                ]) edges
              )
          )
        );
        edges = builtins.listToAttrs (
          map (l: {
            name = l;
            value = id: map (e: e.to) (builtins.filter (e: e.label == l && e.from == id) stored);
          }) letters
        );
        data = builtins.genList (
          ordinal:
          let
            scope = builtins.elemAt data ordinal;
          in
          {
            inherit scope;
            relation = "content";
            datum = [ (contentAt ordinal scope) ];
          }
        ) (builtins.length data);
      };
    };

  # Movement's own measured graphs: content at `x` and `n`, one letter carried.
  movementRows =
    let
      a = from: edge from "a";
      row4 = [
        (a "r" "x")
        (a "r" "p")
        (a "p" "q")
        (a "q" "n")
      ];
      line = [
        (a "x" "n")
        (a "p" "n")
      ];
    in
    builtins.mapAttrs
      (_: edges: {
        inherit edges;
        data = [
          "x"
          "n"
        ];
      })
      {
        inherit row4;
        row5 = row4 ++ [ (a "x" "n") ];
        row6 = [
          (a "r" "x")
          (a "r" "p")
        ]
        ++ line;
        row7 = [
          (a "r" "p")
          (a "r" "x")
        ]
        ++ line;
        # `x` stands on the only route to `n`.
        line = [
          (a "r" "x")
          (a "x" "n")
        ];
      };

  # The same graph with a letter ranked above one that no edge carries.
  ranked =
    args:
    args
    // {
      layers = [
        [ "a" ]
        [ "b" ]
      ];
    };

  # Two routes to `n`, one step and two, both unbeaten under tied letters.
  twoRoutes = {
    data = [ "n" ];
    edges = [
      (edge "r" "a" "n")
      (edge "r" "a" "p")
      (edge "p" "a" "n")
    ];
  };

  # The nearest visible route ends in a LATER derivative state than the first one walked.
  laterState = {
    expression = "a a|b b*";
    data = [ "n" ];
    edges = [
      (edge "r" "a" "p")
      (edge "p" "a" "n")
      (edge "r" "b" "n")
    ];
  };
in
{
  inherit
    edge
    ask
    movementRows
    ranked
    twoRoutes
    laterState
    ;
}
