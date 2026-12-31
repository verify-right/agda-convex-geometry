{-# OPTIONS --safe --without-K #-}
-- Summed domination without individual domination. With weights 1, 1, the
-- lists (4,0) and (2,2) against g = (3,1): (4,0) dominates g, (2,2) does
-- not ((t = 2): Σ(gᵢ − 2)₊ = 1 > 0), and the summed hinges dominate,
-- because (3,3,1,1) is majorized by (4,2,2,0). Hence the summed inequality
-- holds for x², 2·(9 + 1) ≤ 16 + 8. `square-bound-finite` proves it again
-- from the hinge sums at the six entries alone.
module Arithmetic.ConvexOrderMixtureExample where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 1ℚ; _/_; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.List.Relation.Unary.All as All using ([]; _∷_)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes; from-no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst₂)
open import Arithmetic.DiscreteConvexInterpolationRational using (Convex; support⇒convex)
open import Arithmetic.KaramataMajorization using (hingeSum; hinge-dominates; sumBy; Dominated; P)
open import Arithmetic.ConvexOrderMixture
open import Arithmetic.ConvexOrderFinite

private
  q : Data.Integer.Base.ℤ → ℚ
  q z = z / 1

  g x₁ x₂ : List ℚ
  g = q (+ 3) ∷ q (+ 1) ∷ []
  x₁ = q (+ 4) ∷ q (+ 0) ∷ []
  x₂ = q (+ 2) ∷ q (+ 2) ∷ []

  A : Mixture
  A = (1ℚ , x₁) ∷ (1ℚ , x₂) ∷ []

individual-fails : ¬ (hingeSum (q (+ 2)) g ≤ hingeSum (q (+ 2)) x₂)
individual-fails = from-no (hingeSum (q (+ 2)) g Q.≤? hingeSum (q (+ 2)) x₂)

private
  merged-g merged-x : List ℚ
  merged-g = q (+ 3) ∷ q (+ 3) ∷ q (+ 1) ∷ q (+ 1) ∷ []
  merged-x = q (+ 4) ∷ q (+ 2) ∷ q (+ 2) ∷ q (+ 0) ∷ []

  merged : Dominated merged-g merged-x
  merged = refl , prefix
    where
    prefix : ∀ k → P k merged-g ≤ P k merged-x
    prefix 0 = from-yes (P 0 merged-g Q.≤? P 0 merged-x)
    prefix 1 = from-yes (P 1 merged-g Q.≤? P 1 merged-x)
    prefix 2 = from-yes (P 2 merged-g Q.≤? P 2 merged-x)
    prefix 3 = from-yes (P 3 merged-g Q.≤? P 3 merged-x)
    prefix 4 = from-yes (P 4 merged-g Q.≤? P 4 merged-x)
    prefix (suc (suc (suc (suc (suc k))))) = from-yes (q (+ 8) Q.≤? q (+ 8))

summed : ∀ t → total A * hingeSum t g ≤ mix (hinge t) A
summed t =
  subst₂ _≤_
    (lhs (hinge t (q (+ 3))) (hinge t (q (+ 1))))
    (rhs (hinge t (q (+ 4))) (hinge t (q (+ 2))) (hinge t (q (+ 0))))
    (hinge-dominates merged-g merged-x
      ( (from-yes (q (+ 3) Q.≤? q (+ 3)) ∷ from-yes (q (+ 1) Q.≤? q (+ 3)) ∷ from-yes (q (+ 1) Q.≤? q (+ 3)) ∷ [])
      , (from-yes (q (+ 1) Q.≤? q (+ 3)) ∷ from-yes (q (+ 1) Q.≤? q (+ 3)) ∷ [])
      , (from-yes (q (+ 1) Q.≤? q (+ 1)) ∷ [])
      , [] , tt )
      merged t)
  where
  lhs : ∀ a b → a + (a + (b + (b + q (+ 0)))) ≡ (1ℚ + (1ℚ + q (+ 0))) * (a + (b + q (+ 0)))
  lhs = solve-∀
  rhs : ∀ a b c → a + (b + (b + (c + q (+ 0)))) ≡ 1ℚ * (a + (c + q (+ 0))) + (1ℚ * (b + (b + q (+ 0))) + q (+ 0))
  rhs = solve-∀

private
  sq : ℚ → ℚ
  sq x = x * x

  sq-convex : Convex sq
  sq-convex = support⇒convex sq (λ x → x + x) support
    where
    open import Data.Rational.Base using (0ℚ; -_; nonNegative)
    open import Data.Sum.Base using (inj₁; inj₂)
    open import Arithmetic.HingeRepresentationRational using (≤-from-sub; 0≤*)
    square-nonneg : ∀ d → 0ℚ ≤ d * d
    square-nonneg d with Q.≤-total 0ℚ d
    ... | inj₁ p = 0≤* p p
    ... | inj₂ n = subst₂ _≤_ refl (neg² d) (0≤* (Q.neg-antimono-≤ n) (Q.neg-antimono-≤ n))
      where
      neg² : ∀ d → (- d) * (- d) ≡ d * d
      neg² = solve-∀
    gap : ∀ x y → (y - x) * (y - x) ≡ y * y - (x * x + (x + x) * (y - x))
    gap = solve-∀
    support : ∀ x y → sq x + (x + x) * (y - x) ≤ sq y
    support x y = ≤-from-sub (subst₂ _≤_ refl (gap x y) (square-nonneg (y - x)))

square-bound : total A * sumBy sq g ≤ mix sq A
square-bound = karamata-mixture sq sq-convex A g refl refl summed

values : (total A * sumBy sq g ≡ q (+ 20)) Data.Product.Base.× (mix sq A ≡ q (+ 24))
values = refl , refl

square-bound-finite : total A * sumBy sq g ≤ mix sq A
square-bound-finite = karamata-mixture-finite sq sq-convex A g refl refl
  (from-yes (All.all? (λ t → total A * hingeSum t g Q.≤? mix (hinge t) A) (g ++ points (flatten A))))
