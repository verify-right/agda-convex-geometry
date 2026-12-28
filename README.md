# agda-convex-geometry

Constructive convex geometry over ordered fields, mainly in the rational plane, in Agda with
`--safe --without-K`: hulls, separation, polygons, cuts, and Euclidean lengths without real numbers.

A Euclidean length is a square root, so it is not rational. This library adjoins the square roots it
needs to ℚ and keeps a decidable order. No real numbers and no axioms are used.

The [theorem index](docs/THEOREM-INDEX.md) lists results and assumptions.

| Topic | Start with |
|---|---|
| Convex combinations in any rational module | [`Arithmetic.ConvexCalculus`](src/Arithmetic/ConvexCalculus.agda) |
| Hulls of finite point sets, Carathéodory's theorem | [`Arithmetic.PlanarHull`](src/Arithmetic/PlanarHull.agda), [`Arithmetic.Caratheodory`](src/Arithmetic/Caratheodory.agda) |
| Separation of a point from a finite set | [`Arithmetic.Separation`](src/Arithmetic/Separation.agda) |
| Clipping a hull by a half-space, any dimension | [`Arithmetic.ConvexClipTransport`](src/Arithmetic/ConvexClipTransport.agda) |
| K + (−K) as a sum of the edges of a polygon K | [`Arithmetic.Zonogon`](src/Arithmetic/Zonogon.agda) |
| Width and perimeter of polygons | [`Arithmetic.PolygonWidth`](src/Arithmetic/PolygonWidth.agda) |
| Cutting a point set along a line | [`Arithmetic.CutTree`](src/Arithmetic/CutTree.agda), [`Arithmetic.FiniteHullBound`](src/Arithmetic/FiniteHullBound.agda) |
| Euclidean lengths | [`Arithmetic.EuclidLength`](src/Arithmetic/EuclidLength.agda) |
| Ordered groups and ordered domains | [`Arithmetic.OrderedGroup`](src/Arithmetic/OrderedGroup.agda), [`Arithmetic.OrderedDomain`](src/Arithmetic/OrderedDomain.agda) |
| The ordered domains ℚ[√p₁]…[√pₖ] | [`Arithmetic.RadicalTowerOrder`](src/Arithmetic/RadicalTowerOrder.agda) |

The cutting results follow the appendix of Eto, *The Integers We Thought We Knew*
([Corollary A.4 to Lemma A.10](https://hexagonmath.org/pdf/2612.04265v1#page=44)).
Each module states which hypotheses remain.

## Dependencies

The Agda standard library 2.4.1,
[agda-number-theory](https://github.com/verify-right/agda-number-theory),
[agda-polynomial-algebra](https://github.com/verify-right/agda-polynomial-algebra),
[agda-probability](https://github.com/verify-right/agda-probability),
[agda-linear-algebra](https://github.com/verify-right/agda-linear-algebra) and
[agda-module-theory](https://github.com/verify-right/agda-module-theory).
[agda-tensor-geometry](https://github.com/verify-right/agda-tensor-geometry) uses this library for prices.

    agda --safe --without-K src/ConvexGeometry.agda

## Origins

Lean code, papers and textbooks behind each module are in the Origin column of the [theorem index](docs/THEOREM-INDEX.md).
