{-# OPTIONS --safe --without-K #-}
-- Convex order of finite weighted point lists over ℚ, and Karamata for
-- mixtures.
--
-- A weighted list A has entries (weight , point); E f A = Σ c·f x. Its mass
-- is E 1 A and its first moment is E id A.
--   `convex-order`       equal mass, equal first moment and
--                        E (· − t)₊ A ≤ E (· − t)₊ B for all t give
--                        E f A ≤ E f B for every convex f.
--   `convex-order-weak`  for f also nondecreasing, the first moments need
--                        only satisfy ≤.
--   `convex-order-converse`  the convex inequalities imply the three
--                        hypotheses.
--   `karamata-mixture`   lists x_p with weights c_p against one list g:
--                        equal weighted mass and first moment and domination
--                        of the summed hinges give
--                        (Σ c_p)·Σ f gᵢ ≤ Σ_p c_p Σ_i f x_{p,i} .
--                        No single x_p need dominate g.
-- Weights may have any sign: only the three hypotheses are used. No list
-- need be sorted, and lengths may differ.
-- Sources: Hardy, Littlewood, Pólya, Inequalities, Thm. 108; M. Shaked and
-- J. G. Shanthikumar, Stochastic Orders, Thm. 3.A.1 (convex order and
-- stop-loss transforms), https://doi.org/10.1007/978-0-387-34675-5 .
module Arithmetic.ConvexOrderMixture where

open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Base using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Arithmetic.HingeRepresentationRational
open import Arithmetic.DiscreteConvexInterpolationRational
open import Arithmetic.KaramataMajorization using (sumBy; hingeSum; hinge-convex; hinge-increasing)

-- (weight , point)
Weighted : Set
Weighted = List (ℚ × ℚ)

E : (ℚ → ℚ) → Weighted → ℚ
E f [] = 0ℚ
E f ((c , x) ∷ A) = c * f x + E f A

points : Weighted → List ℚ
points = map proj₂

one : ℚ → ℚ
one _ = 1ℚ

hinge : ℚ → ℚ → ℚ
hinge t x = pos (x - t)

record ConvexDominated (A B : Weighted) : Set where
  field
    mass : E one A ≡ E one B
    moment : E id A ≡ E id B
    hinges : ∀ t → E (hinge t) A ≤ E (hinge t) B

E-cong : ∀ f g A → (∀ z → z ∈ points A → f z ≡ g z) → E f A ≡ E g A
E-cong f g [] _ = refl
E-cong f g ((c , x) ∷ A) h =
  cong₂ _+_ (cong (c *_) (h x (here refl))) (E-cong f g A (λ z m → h z (there m)))

private
  E-H-[] : ∀ A → E (H []) A ≡ 0ℚ
  E-H-[] [] = refl
  E-H-[] ((c , x) ∷ A) = cong₂ _+_ (Q.*-zeroʳ c) (E-H-[] A)

  E-H-∷ : ∀ d t hs A → E (H ((d , t) ∷ hs)) A ≡ d * E (hinge t) A + E (H hs) A
  E-H-∷ d t hs [] = sym (trans (Q.+-identityʳ (d * 0ℚ)) (Q.*-zeroʳ d))
  E-H-∷ d t hs ((c , x) ∷ A) =
    trans (cong (c * H ((d , t) ∷ hs) x +_) (E-H-∷ d t hs A))
          (ring c d (hinge t x) (H hs x) (E (hinge t) A) (E (H hs) A))
    where
    ring : ∀ c d p h s u → c * (d * p + h) + (d * s + u) ≡ d * (c * p + s) + (c * h + u)
    ring = solve-∀

  E-H-mono : ∀ hs → Nonneg hs → ∀ A B → (∀ t → E (hinge t) A ≤ E (hinge t) B) → E (H hs) A ≤ E (H hs) B
  E-H-mono [] _ A B _ = Q.≤-reflexive (trans (E-H-[] A) (sym (E-H-[] B)))
  E-H-mono ((d , t) ∷ hs) (d≥0 ∷ nn) A B h =
    subst₂ _≤_ (sym (E-H-∷ d t hs A)) (sym (E-H-∷ d t hs B))
      (Q.+-mono-≤ (*-mono d≥0 (h t)) (E-H-mono hs nn A B h))

  E-affine : ∀ α β g A → E (λ x → α + β * x + g x) A ≡ α * E one A + β * E id A + E g A
  E-affine α β g [] = sym (cong₂ (λ u v → u + v + 0ℚ) (Q.*-zeroʳ α) (Q.*-zeroʳ β))
  E-affine α β g ((c , x) ∷ A) =
    trans (cong (c * (α + β * x + g x) +_) (E-affine α β g A))
          (ring c α β x (g x) (E one A) (E id A) (E g A))
    where
    ring : ∀ c α β x y m s u →
      c * (α + β * x + y) + (α * m + β * s + u) ≡ α * (c * 1ℚ + m) + β * (c * x + s) + (c * y + u)
    ring = solve-∀

  compare : ∀ f A B → E one A ≡ E one B → (∀ t → E (hinge t) A ≤ E (hinge t) B) →
    (F : HingeForm f (points A ++ points B)) → HingeForm.β F * E id A ≤ HingeForm.β F * E id B →
    E f A ≤ E f B
  compare f A B mass hin F βm =
    subst₂ _≤_ (sym (expand A (λ z m → agrees z (∈-++⁺ˡ m))))
               (sym (expand B (λ z m → agrees z (∈-++⁺ʳ (points A) m))))
      (Q.+-mono-≤ (Q.+-mono-≤ (Q.≤-reflexive (cong (α *_) mass)) βm) (E-H-mono hs nonneg A B hin))
    where
    open HingeForm F
    expand : ∀ C → (∀ z → z ∈ points C → f z ≡ α + β * z + H hs z) →
      E f C ≡ α * E one C + β * E id C + E (H hs) C
    expand C h = trans (E-cong f _ C h) (E-affine α β (H hs) C)

convex-order : ∀ f → Convex f → ∀ A B → ConvexDominated A B → E f A ≤ E f B
convex-order f cv A B d =
  let F = hinge-form f cv (points A ++ points B)
  in compare f A B mass hinges F (Q.≤-reflexive (cong (HingeForm.β F *_) moment))
  where open ConvexDominated d

convex-order-weak : ∀ f → Convex f → Increasing f → ∀ A B → E one A ≡ E one B → E id A ≤ E id B →
  (∀ t → E (hinge t) A ≤ E (hinge t) B) → E f A ≤ E f B
convex-order-weak f cv inc A B mass moment hin =
  let F , β≥0 = hinge-form-increasing f cv inc (points A ++ points B)
  in compare f A B mass hin F (*-mono β≥0 moment)

private
  E-neg : ∀ f A → E (λ x → - f x) A ≡ - E f A
  E-neg f [] = refl
  E-neg f ((c , x) ∷ A) = trans (cong (c * (- f x) +_) (E-neg f A)) (ring c (f x) (E f A))
    where
    ring : ∀ c y s → c * (- y) + - s ≡ - (c * y + s)
    ring = solve-∀

  neg-neg : ∀ x → - (- x) ≡ x
  neg-neg = solve-∀

  neg-≤⇒≥ : ∀ f A B → E (λ x → - f x) A ≤ E (λ x → - f x) B → E f B ≤ E f A
  neg-≤⇒≥ f A B h =
    subst₂ _≤_ (neg-neg (E f B)) (neg-neg (E f A))
      (Q.neg-antimono-≤ (subst₂ _≤_ (E-neg f A) (E-neg f B) h))

  affine-convex : ∀ f s → (∀ x y → f x + s * (y + - x) ≡ f y) → Convex f
  affine-convex f s e = support⇒convex f (λ _ → s) (λ x y → Q.≤-reflexive (e x y))

convex-order-converse : ∀ A B → (∀ f → Convex f → E f A ≤ E f B) → ConvexDominated A B
convex-order-converse A B h = record
  { mass = Q.≤-antisym (h one (affine-convex one 0ℚ (λ x y → r₁ (y + - x))))
      (neg-≤⇒≥ one A B (h (λ x → - one x) (affine-convex _ 0ℚ (λ x y → r₂ (y + - x)))))
  ; moment = Q.≤-antisym (h id (affine-convex id 1ℚ r₃))
      (neg-≤⇒≥ id A B (h (λ x → - x) (affine-convex _ (- 1ℚ) r₄)))
  ; hinges = λ t → h (hinge t) (hinge-convex t)
  }
  where
  r₁ : ∀ d → 1ℚ + 0ℚ * d ≡ 1ℚ
  r₁ = solve-∀
  r₂ : ∀ d → - 1ℚ + 0ℚ * d ≡ - 1ℚ
  r₂ = solve-∀
  r₃ : ∀ x y → x + 1ℚ * (y + - x) ≡ y
  r₃ = solve-∀
  r₄ : ∀ x y → - x + - 1ℚ * (y + - x) ≡ - y
  r₄ = solve-∀

------------------------------------------------------------------------
-- Mixtures.

-- (weight , list)
Mixture : Set
Mixture = List (ℚ × List ℚ)

mix : (ℚ → ℚ) → Mixture → ℚ
mix f [] = 0ℚ
mix f ((c , xs) ∷ A) = c * sumBy f xs + mix f A

total : Mixture → ℚ
total [] = 0ℚ
total ((c , _) ∷ A) = c + total A

flatten : Mixture → Weighted
flatten [] = []
flatten ((c , xs) ∷ A) = map (c ,_) xs ++ flatten A

E-++ : ∀ f A B → E f (A ++ B) ≡ E f A + E f B
E-++ f [] B = sym (Q.+-identityˡ (E f B))
E-++ f ((c , x) ∷ A) B =
  trans (cong (c * f x +_) (E-++ f A B)) (sym (Q.+-assoc (c * f x) (E f A) (E f B)))

E-scale : ∀ f c xs → E f (map (c ,_) xs) ≡ c * sumBy f xs
E-scale f c [] = sym (Q.*-zeroʳ c)
E-scale f c (x ∷ xs) =
  trans (cong (c * f x +_) (E-scale f c xs)) (sym (Q.*-distribˡ-+ c (f x) (sumBy f xs)))

E-flatten : ∀ f A → E f (flatten A) ≡ mix f A
E-flatten f [] = refl
E-flatten f ((c , xs) ∷ A) =
  trans (E-++ f (map (c ,_) xs) (flatten A)) (cong₂ _+_ (E-scale f c xs) (E-flatten f A))

private
  -- The mixture that uses g in every component.
  constant : List ℚ → Mixture → Mixture
  constant g = map (λ p → proj₁ p , g)

  mix-constant : ∀ f g A → mix f (constant g A) ≡ total A * sumBy f g
  mix-constant f g [] = sym (Q.*-zeroˡ (sumBy f g))
  mix-constant f g ((c , _) ∷ A) =
    trans (cong (c * sumBy f g +_) (mix-constant f g A)) (sym (Q.*-distribʳ-+ (sumBy f g) c (total A)))

  E-constant : ∀ f g A → E f (flatten (constant g A)) ≡ total A * sumBy f g
  E-constant f g A = trans (E-flatten f (constant g A)) (mix-constant f g A)

karamata-mixture : ∀ f → Convex f → ∀ A g →
  mix one A ≡ total A * sumBy one g →
  mix id A ≡ total A * sumBy id g →
  (∀ t → total A * hingeSum t g ≤ mix (hinge t) A) →
  total A * sumBy f g ≤ mix f A
karamata-mixture f cv A g mass moment hin =
  subst₂ _≤_ (E-constant f g A) (E-flatten f A)
    (convex-order f cv (flatten (constant g A)) (flatten A) (record
      { mass = trans (E-constant one g A) (trans (sym mass) (sym (E-flatten one A)))
      ; moment = trans (E-constant id g A) (trans (sym moment) (sym (E-flatten id A)))
      ; hinges = λ t → subst₂ _≤_ (sym (E-constant (hinge t) g A)) (sym (E-flatten (hinge t) A)) (hin t)
      }))
