{-# OPTIONS --safe --without-K #-}
-- Second differences of a grid function centred at one common point.
--
-- `Arithmetic.GridSecondDifference.Dvec` evaluates the i-th second difference at
-- a centre whose i-th coordinate is j_i + 1 and whose other coordinates are j_l.
-- Here the centre is j + (1,…,1) for every i:
--     Δ_i g (j) = g(j + 1 + e_i) + g(j + 1 − e_i) − 2 g(j + 1).
-- Then one grid point serves all coordinates, which the nearly straight path
-- bound needs (one pair of endpoints for every listed vector).
--
-- Results.
--  * `centred-second-difference-sum`: with `Lip` constants s_i,
--      N · Σ_{j ∈ [0,N)^b} Σ_i Δ_i g (j) ≤ N^b · 2 Σ s_i.
--  * `exists-small-centred-differences`: with every Δ_i g ≥ 0 (`cConv`), some grid
--      point j has N · Δ_i g (j) ≤ 2 Σ s_k for every i.
--
-- Proof idea.  As for `GridSecondDifference`: telescoping along the first
-- coordinate (the other coordinates are fixed at j_l + 1), then induction on the
-- dimension with the first coordinate fixed at t + 1.
module Arithmetic.CentredGridDifference where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_; _≤_; 0ℤ)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; map)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.GridSecondDifference

-- second difference in the first coordinate, other coordinates at j_l + 1
Δ₁ : ∀ {b} → (Vec ℕ (suc b) → ℤ) → ℕ → Vec ℕ b → ℤ
Δ₁ g t js = g (suc (suc t) ∷ map suc js) + g (t ∷ map suc js) - (+ 2 * g (suc t ∷ map suc js))

cDvec : ∀ b → (Vec ℕ b → ℤ) → Vec ℕ b → Vec ℤ b
cDvec zero g [] = []
cDvec (suc b) g (t ∷ js) = Δ₁ g t js ∷ cDvec b (λ ks → g (suc t ∷ ks)) js

cD : ∀ b → (Vec ℕ b → ℤ) → Vec ℕ b → ℤ
cD b g j = vsum (cDvec b g j)

-- every centred second difference is nonnegative
cConv : ∀ b → (Vec ℕ b → ℤ) → Set
cConv zero g = ⊤
cConv (suc b) g = (∀ t js → 0ℤ ≤ Δ₁ g t js) × (∀ t → cConv b (λ ks → g (suc t ∷ ks)))

private
  arith : ∀ x y s′ t → x * (y * (+ 2 * s′)) + x * (y * (+ 2 * t)) ≡ (x * y) * (+ 2 * (s′ + t))
  arith = solve-∀

module _ (N : ℕ) where
  open Grid N

  centred-second-difference-sum : ∀ b ss g → Lip b ss g →
    + N * Gsum b (cD b g) ≤ + (N ℕ.^ b) * (+ 2 * + vsumℕ ss)
  centred-second-difference-sum zero [] g _ = ℤ.≤-reflexive (trans (ℤ.*-zeroʳ (+ N)) (sym (ℤ.*-zeroʳ (+ 1))))
  centred-second-difference-sum (suc b) (s ∷ ss) g ((up , down) , tl) = go
    where
    open ℤ.≤-Reasoning
    A B : ℤ
    A = Gsum b (λ js → Σ< N (λ t → Δ₁ g t js))
    B = Σ< N (λ t → Gsum b (cD b (λ ks → g (suc t ∷ ks))))
    X Y Y′ : ℤ
    X = + N
    Y = + (N ℕ.^ b)
    Y′ = + 2 * + vsumℕ ss

    eq : Gsum (suc b) (cD (suc b) g) ≡ A + B
    eq = trans (Gsum-cong b (λ js → Σ<-add N (λ t → Δ₁ g t js) (λ t → cD b (λ ks → g (suc t ∷ ks)) js)))
         (trans (Gsum-add b _ _)
                (cong (λ z → A + z) (Gsum-Σ b N (λ t → cD b (λ ks → g (suc t ∷ ks))))))

    A≤ : A ≤ Y * (+ 2 * + s)
    A≤ = begin
      A ≤⟨ Gsum-mono b (λ js → line-bound N s (λ t → g (t ∷ map suc js)) (λ t → up t (map suc js)) (λ t → down t (map suc js))) ⟩
      Gsum b (λ _ → + 2 * + s) ≡⟨ Gsum-const b (+ 2 * + s) ⟩
      Y * (+ 2 * + s) ∎

    B≤ : X * B ≤ X * (Y * Y′)
    B≤ = begin
      X * B ≡⟨ sym (Σ<-scale N X _) ⟩
      Σ< N (λ t → X * Gsum b (cD b (λ ks → g (suc t ∷ ks)))) ≤⟨ Σ<-mono N (λ t → centred-second-difference-sum b ss _ (tl (suc t))) ⟩
      Σ< N (λ _ → Y * Y′) ≡⟨ Σ<-const N _ ⟩
      X * (Y * Y′) ∎

    go : X * Gsum (suc b) (cD (suc b) g) ≤ + (N ℕ.^ suc b) * (+ 2 * + (s ℕ.+ vsumℕ ss))
    go = begin
      X * Gsum (suc b) (cD (suc b) g) ≡⟨ cong (X *_) eq ⟩
      X * (A + B) ≡⟨ ℤ.*-distribˡ-+ X A B ⟩
      X * A + X * B ≤⟨ ℤ.+-mono-≤ (ℤ.*-monoˡ-≤-nonNeg X A≤) B≤ ⟩
      X * (Y * (+ 2 * + s)) + X * (Y * Y′) ≡⟨ arith X Y (+ s) (+ vsumℕ ss) ⟩
      (X * Y) * (+ 2 * (+ s + + vsumℕ ss)) ≡⟨ cong₂ _*_ (sym (ℤ.pos-* N (N ℕ.^ b))) (cong (+ 2 *_) (sym (ℤ.pos-+ s (vsumℕ ss)))) ⟩
      + (N ℕ.^ suc b) * (+ 2 * + (s ℕ.+ vsumℕ ss)) ∎

cAll-nonneg : ∀ b g → cConv b g → ∀ j → All (0ℤ ≤_) (cDvec b g j)
cAll-nonneg zero g c [] = []
cAll-nonneg (suc b) g (c₀ , cs) (t ∷ js) = c₀ t js ∷ cAll-nonneg b _ (cs t) js

module _ (n : ℕ) where
  -- Some grid point has N · Δ_i g (j) ≤ 2 Σ s_k simultaneously for every coordinate i.
  exists-small-centred-differences : ∀ b ss g → Lip b ss g → cConv b g →
    ∃ λ j → All (ℕ._< suc n) j × (∀ i → + suc n * lookup (cDvec b g j) i ≤ + 2 * + vsumℕ ss)
  exists-small-centred-differences b ss g lip cv with
    Gsum-exists n b {F = λ j → + suc n * cD b g j}
      (subst (_≤ _) (sym (Grid.Gsum-scale (suc n) b (+ suc n) (cD b g))) (centred-second-difference-sum (suc n) b ss g lip))
  ... | j , all , le = j , all , λ i →
    ℤ.≤-trans (ℤ.*-monoˡ-≤-nonNeg (+ suc n) (lookup-≤-vsum (cAll-nonneg b g cv j) i)) le
