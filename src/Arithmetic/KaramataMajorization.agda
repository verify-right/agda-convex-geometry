{-# OPTIONS --safe --without-K #-}
-- Majorization of finite rational lists and the Karamata inequality.
--
-- P k xs is the sum of the first k entries. `Dominated a b` says that a and
-- b have equal length and P k a ≤ P k b for every k; with equal totals this
-- is majorization a ≺ b. Lists that majorization compares are written in
-- decreasing order; only a needs to be decreasing below.
--   `hinge-dominates`   Dominated a b ⇒ Σ (aᵢ − t)₊ ≤ Σ (bᵢ − t)₊ .
--   `hinge-converse`    for decreasing b, the hinge inequalities for all t
--                       give P k a ≤ P k b.
--   `karamata`          Dominated a b, S a ≡ S b, f convex ⇒ Σ f aᵢ ≤ Σ f bᵢ.
--   `karamata-weak`     f convex and nondecreasing needs no equal totals.
--   `karamata-converse` for decreasing b, the convex inequalities imply
--                       domination.
-- Proof of `karamata`: on the finitely many entries, f is affine plus a
-- nonnegative hinge sum (`Arithmetic.DiscreteConvexInterpolationRational`);
-- each hinge sum is a maximum of prefix expressions.
-- Sources: J. Karamata, Sur une inégalité relative aux fonctions convexes,
-- Publ. Math. Univ. Belgrade 1 (1932) 145–148; Hardy, Littlewood, Pólya,
-- Inequalities, Thm. 108; Marshall, Olkin, Arnold, Inequalities: Theory of
-- Majorization, Prop. 4.B.2, https://doi.org/10.1007/978-0-387-68276-1 .
-- Integer counterparts: `Arithmetic.HingeComparison` (agda-tensor-geometry)
-- and `Arithmetic.ConvexFunctional` (agda-linear-algebra).
module Arithmetic.KaramataMajorization where

open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.HingeRepresentationRational
open import Arithmetic.DiscreteConvexInterpolationRational

S : List ℚ → ℚ
S [] = 0ℚ
S (x ∷ xs) = x + S xs

sumBy : (ℚ → ℚ) → List ℚ → ℚ
sumBy f [] = 0ℚ
sumBy f (x ∷ xs) = f x + sumBy f xs

P : ℕ → List ℚ → ℚ
P zero _ = 0ℚ
P (suc k) [] = 0ℚ
P (suc k) (x ∷ xs) = x + P k xs

Dominated : List ℚ → List ℚ → Set
Dominated a b = length a ≡ length b × (∀ k → P k a ≤ P k b)

Decreasing : List ℚ → Set
Decreasing [] = ⊤
Decreasing (x ∷ xs) = All (_≤ x) xs × Decreasing xs

hingeSum : ℚ → List ℚ → ℚ
hingeSum t = sumBy (λ x → pos (x - t))

private
  -- Σ_{i<k} (xᵢ − t), stopping at the end of the list.
  Qk : ℚ → ℕ → List ℚ → ℚ
  Qk t zero _ = 0ℚ
  Qk t (suc k) [] = 0ℚ
  Qk t (suc k) (x ∷ xs) = (x - t) + Qk t k xs

  0≤hingeSum : ∀ t xs → 0ℚ ≤ hingeSum t xs
  0≤hingeSum t [] = Q.≤-refl
  0≤hingeSum t (x ∷ xs) = Q.+-mono-≤ (0≤pos (x - t)) (0≤hingeSum t xs)

  Qk≤hinge : ∀ t k xs → Qk t k xs ≤ hingeSum t xs
  Qk≤hinge t zero xs = 0≤hingeSum t xs
  Qk≤hinge t (suc k) [] = Q.≤-refl
  Qk≤hinge t (suc k) (x ∷ xs) = Q.+-mono-≤ (≤pos (x - t)) (Qk≤hinge t k xs)

  Qk-diff : ∀ t k a b → length a ≡ length b → Qk t k a + P k b ≡ Qk t k b + P k a
  Qk-diff t zero a b _ = refl
  Qk-diff t (suc k) [] [] _ = refl
  Qk-diff t (suc k) (x ∷ a) (y ∷ b) l =
    trans (ring₁ x t (Qk t k a) y (P k b))
      (trans (cong ((x - t) + (y - t) + t +_) (Qk-diff t k a b (N.suc-injective l)))
             (ring₂ x t (Qk t k b) y (P k a)))
    where
    ring₁ : ∀ x t q y p → (x - t) + q + (y + p) ≡ (x - t) + (y - t) + t + (q + p)
    ring₁ = solve-∀
    ring₂ : ∀ x t q y p → (x - t) + (y - t) + t + (q + p) ≡ (y - t) + q + (x + p)
    ring₂ = solve-∀

  hinge-zero : ∀ t xs → All (_≤ t) xs → hingeSum t xs ≡ 0ℚ
  hinge-zero t [] [] = refl
  hinge-zero t (x ∷ xs) (p ∷ ps) = trans (cong₂ _+_ (pos-below p) (hinge-zero t xs ps)) (Q.+-identityˡ 0ℚ)

  below : ∀ {x t : ℚ} {xs} → x ≤ t → All (_≤ x) xs → All (_≤ t) xs
  below h [] = []
  below h (p ∷ ps) = Q.≤-trans p h ∷ below h ps

  -- For decreasing xs some prefix attains the hinge sum.
  attained : ∀ t xs → Decreasing xs → Σ ℕ (λ k → hingeSum t xs ≡ Qk t k xs)
  attained t [] _ = 0 , refl
  attained t (x ∷ xs) (le , dec) with x Q.≤? t
  ... | yes x≤t = 0 , hinge-zero t (x ∷ xs) (x≤t ∷ below x≤t le)
  ... | no x≰t = let k , e = attained t xs dec in
    suc k , cong₂ _+_ (pos-above (Q.<⇒≤ (Q.≰⇒> x≰t))) e

≤-cancel : ∀ {x y u v} → x + v ≡ y + u → x ≤ y → u ≤ v
≤-cancel {x} {y} {u} {v} e h = ≤-from-sub (subst (0ℚ ≤_) eq (0≤-sub h))
  where
  r₁ : ∀ x y v → y - x ≡ y + v - (x + v)
  r₁ = solve-∀
  r₂ : ∀ y u v → y + v - (y + u) ≡ v - u
  r₂ = solve-∀
  eq : y - x ≡ v - u
  eq = trans (r₁ x y v) (trans (cong (λ z → y + v - z) e) (r₂ y u v))

hinge-dominates : ∀ a b → Decreasing a → Dominated a b → ∀ t → hingeSum t a ≤ hingeSum t b
hinge-dominates a b dec (l , pre) t =
  let k , e = attained t a dec
  in Q.≤-trans (Q.≤-reflexive e)
       (Q.≤-trans (≤-cancel (trans (Q.+-comm (P k a) (Qk t k b)) (sym (trans (Q.+-comm (P k b) (Qk t k a)) (Qk-diff t k a b l)))) (pre k))
                  (Qk≤hinge t k b))

private
  -- For decreasing b the threshold b_k makes the k-th prefix attain the
  -- hinge sum.
  threshold : ∀ k y ys → Decreasing (y ∷ ys) →
    Σ ℚ (λ t → t ≤ y × hingeSum t (y ∷ ys) ≡ Qk t (suc k) (y ∷ ys))
  threshold zero y ys (le , _) = y , Q.≤-refl ,
    cong₂ _+_ (pos-above {y} {y} Q.≤-refl) (hinge-zero y ys le)
  threshold (suc k) y [] _ = y , Q.≤-refl , cong₂ _+_ (pos-above {y} {y} Q.≤-refl) refl
  threshold (suc k) y (z ∷ zs) ((z≤y ∷ _) , dec) =
    let t , t≤z , e = threshold k z zs dec
        t≤y = Q.≤-trans t≤z z≤y
    in t , t≤y , cong₂ _+_ (pos-above {y} {t} t≤y) e

hinge-converse : ∀ a b → Decreasing b → length a ≡ length b → (∀ t → hingeSum t a ≤ hingeSum t b) → ∀ k → P k a ≤ P k b
hinge-converse a b _ _ _ zero = Q.≤-refl
hinge-converse [] [] _ _ _ (suc k) = Q.≤-refl
hinge-converse a@(_ ∷ _) b@(y ∷ ys) dec l h (suc k) =
  let t , _ , e = threshold k y ys dec
  in ≤-cancel (Qk-diff t (suc k) a b l) (Q.≤-trans (Qk≤hinge t (suc k) a) (Q.≤-trans (h t) (Q.≤-reflexive e)))

------------------------------------------------------------------------
-- Karamata.

sumBy-cong : ∀ f g xs → (∀ z → z ∈ xs → f z ≡ g z) → sumBy f xs ≡ sumBy g xs
sumBy-cong f g [] _ = refl
sumBy-cong f g (x ∷ xs) h = cong₂ _+_ (h x (here refl)) (sumBy-cong f g xs (λ z m → h z (there m)))

-- Summing a hinge combination over a list sums each hinge separately.
hingeSum-split : ∀ c t hs xs → sumBy (H ((c , t) ∷ hs)) xs ≡ c * hingeSum t xs + sumBy (H hs) xs
hingeSum-split c t hs [] = sym (trans (Q.+-identityʳ (c * 0ℚ)) (Q.*-zeroʳ c))
hingeSum-split c t hs (x ∷ xs) =
  trans (cong (H ((c , t) ∷ hs) x +_) (hingeSum-split c t hs xs)) (ring c (pos (x - t)) (H hs x) (hingeSum t xs) (sumBy (H hs) xs))
  where
  ring : ∀ c p h s u → c * p + h + (c * s + u) ≡ c * (p + s) + (h + u)
  ring = solve-∀

private
  H-sum-dominates : ∀ hs → Nonneg hs → ∀ a b → Decreasing a → Dominated a b → sumBy (H hs) a ≤ sumBy (H hs) b
  H-sum-dominates [] [] a b _ (l , _) = Q.≤-reflexive (zeros a b l)
    where
    zeros : ∀ a b → length a ≡ length b → sumBy (λ _ → 0ℚ) a ≡ sumBy (λ _ → 0ℚ) b
    zeros [] [] _ = refl
    zeros (_ ∷ a) (_ ∷ b) l = cong (0ℚ +_) (zeros a b (N.suc-injective l))
  H-sum-dominates ((c , t) ∷ hs) (c≥0 ∷ nn) a b dec dom =
    subst₂ _≤_ (sym (hingeSum-split c t hs a)) (sym (hingeSum-split c t hs b))
      (Q.+-mono-≤ (*-mono c≥0 (hinge-dominates a b dec dom t)) (H-sum-dominates hs nn a b dec dom))
  affine-sum : ∀ α β g a b → length a ≡ length b →
    sumBy (λ x → α + β * x + g x) a + (β * S b + sumBy g b) ≡ sumBy (λ x → α + β * x + g x) b + (β * S a + sumBy g a)
  affine-sum α β g [] [] _ = refl
  affine-sum α β g (x ∷ a) (y ∷ b) l =
    trans (ring₁ α β x (g x) (sumBy (λ x → α + β * x + g x) a) y (S b) (g y) (sumBy g b))
      (trans (cong (α + β * x + g x + (β * y + g y) +_) (affine-sum α β g a b (N.suc-injective l)))
             (ring₂ α β x (g x) (sumBy (λ x → α + β * x + g x) b) y (S a) (g y) (sumBy g a)))
    where
    ring₁ : ∀ α β x gx A y s gy G → α + β * x + gx + A + (β * (y + s) + (gy + G)) ≡ α + β * x + gx + (β * y + gy) + (A + (β * s + G))
    ring₁ = solve-∀
    ring₂ : ∀ α β x gx B y s gy G → α + β * x + gx + (β * y + gy) + (B + (β * s + G)) ≡ α + β * y + gy + B + (β * (x + s) + (gx + G))
    ring₂ = solve-∀

  compare : ∀ f a b → Decreasing a → Dominated a b → (F : HingeForm f (a ++ b)) →
    HingeForm.β F * S a ≤ HingeForm.β F * S b → sumBy f a ≤ sumBy f b
  compare f a b dec dom F βS =
    subst₂ _≤_ (sym (sumBy-cong f g a (λ z m → agrees z (∈-++⁺ˡ m))))
               (sym (sumBy-cong f g b (λ z m → agrees z (∈-++⁺ʳ a m))))
      (≤-cancel (trans (Q.+-comm (β * S a + sumBy (H hs) a) (sumBy g b))
                   (trans (sym (affine-sum α β (H hs) a b (proj₁ dom))) (Q.+-comm (sumBy g a) (β * S b + sumBy (H hs) b))))
        (Q.+-mono-≤ βS (H-sum-dominates hs nonneg a b dec dom)))
    where
    open HingeForm F
    g = λ x → α + β * x + H hs x

karamata : ∀ f → Convex f → ∀ a b → Decreasing a → Dominated a b → S a ≡ S b → sumBy f a ≤ sumBy f b
karamata f cv a b dec dom tot =
  let F = hinge-form f cv (a ++ b)
  in compare f a b dec dom F (Q.≤-reflexive (cong (HingeForm.β F *_) tot))

private
  S-full : ∀ xs → P (length xs) xs ≡ S xs
  S-full [] = refl
  S-full (x ∷ xs) = cong (x +_) (S-full xs)

dominated-total : ∀ a b → Dominated a b → S a ≤ S b
dominated-total a b (l , pre) =
  subst₂ _≤_ (S-full a) (trans (cong (λ n → P n b) l) (S-full b)) (pre (length a))

karamata-weak : ∀ f → Convex f → Increasing f → ∀ a b → Decreasing a → Dominated a b → sumBy f a ≤ sumBy f b
karamata-weak f cv inc a b dec dom =
  let F , β≥0 = hinge-form-increasing f cv inc (a ++ b)
  in compare f a b dec dom F (*-mono β≥0 (dominated-total a b dom))

hinge-convex : ∀ t → Convex (λ x → pos (x - t))
hinge-convex t = support⇒convex _ (step t) (pos-support t)

hinge-increasing : ∀ t → Increasing (λ x → pos (x - t))
hinge-increasing t {x} {y} x≤y = Q.⊔-monoˡ-≤ 0ℚ (Q.+-monoˡ-≤ (- t) x≤y)

karamata-converse : ∀ a b → Decreasing b → length a ≡ length b →
  (∀ f → Convex f → Increasing f → sumBy f a ≤ sumBy f b) → Dominated a b
karamata-converse a b dec l h = l , hinge-converse a b dec l (λ t → h _ (hinge-convex t) (hinge-increasing t))
