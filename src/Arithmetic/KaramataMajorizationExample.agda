{-# OPTIONS --safe --without-K #-}
-- Executable checks: (2,2) ≺ (3,1), the interpolant of three values of x²,
-- its hinge coefficients, and an Abel remainder.
module Arithmetic.KaramataMajorizationExample where

open import Data.List.Base using (List; []; _∷_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_; _*_)
open import Data.Rational.Properties using (_<?_; _≤?_)
open import Data.List.Relation.Unary.Linked using (_∷_; [-])
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.HingeRepresentationRational using (H; slope)
open import Arithmetic.DiscreteConvexInterpolationRational using (interp; coeffs; nodes; Convex; interp-convex)
open import Arithmetic.KaramataMajorization using (sumBy; hingeSum)
open import Arithmetic.AbelSummationPrefix using (remainder; pairing)

private
  q : Data.Integer.Base.ℤ → ℚ
  q z = z / 1

  sq : ℚ → ℚ
  sq x = x * x

sorted-nodes : nodes (q (+ 3) ∷ q (+ 1) ∷ q (+ 2) ∷ q (+ 2) ∷ []) ≡ q (+ 1) ∷ q (+ 2) ∷ q (+ 3) ∷ []
sorted-nodes = refl

-- x² at 1, 2, 3: slopes 3 and 5, one breakpoint at 2 with jump 2.
square-coeffs : coeffs sq (q (+ 1)) (q (+ 2) ∷ q (+ 3) ∷ []) ≡ (q (+ 2) , q (+ 2)) ∷ []
square-coeffs = refl

between-nodes : interp sq (q (+ 1)) (q (+ 2) ∷ q (+ 3) ∷ []) (+ 5 / 2) ≡ + 13 / 2
between-nodes = refl

square-sums : sumBy sq (q (+ 2) ∷ q (+ 2) ∷ []) ≡ q (+ 8)
square-sums = refl
-- Convex node values give a convex function on all of ℚ.
square-interp-convex : Convex (interp sq (q (+ 1)) (q (+ 2) ∷ q (+ 3) ∷ []))
square-interp-convex = interp-convex sq (q (+ 1)) (q (+ 2) ∷ q (+ 3) ∷ [])
  (from-yes (q (+ 1) <? q (+ 2)) ∷ from-yes (q (+ 2) <? q (+ 3)) ∷ [-])
  (from-yes (q (+ 3) ≤? q (+ 5)) , tt)

hinge-at-two : hingeSum (q (+ 2)) (q (+ 3) ∷ q (+ 1) ∷ []) ≡ q (+ 1)
hinge-at-two = refl

-- weights (5,3), increments (+1,−1): the pairing 2 is the remainder.
abel-gap : remainder (q (+ 0)) ((q (+ 5) , q (+ 1)) ∷ (q (+ 3) , q (Data.Integer.Base.-[1+ 0 ])) ∷ []) ≡ q (+ 2)
abel-gap = refl
