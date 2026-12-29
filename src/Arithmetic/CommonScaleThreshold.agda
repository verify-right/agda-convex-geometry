{-# OPTIONS --safe --without-K #-}
-- Rational arithmetic of the rank-independent scale for finite Hadamard tests.
--
-- Data (rational): D, U, V, H₂ ≥ 0, H, δ ≥ 0, and scales 0 < t ≤ t₀ with
--     32 (1 + H₂) δ ≤ 1             (δ = 1/[32(1+H₂)] in the source),
--     16 (1 + D + U + V) t₀ ≤ δ     (t₀ = δ/[16(1+D+U+V)] in the source).
-- Constants are scaled by 16 so that no division is used.
--
-- Results.
--  * `t-small` : 16 t (D+U+V) < δ.
--  * `δ≤1`     : δ ≤ 1.
--  * `row-pin` : from  16 Zₜ ≤ 16 r + 16 δH + δ + 16 tU  (that is Zₜ ≤ r + δH + δ/16 + tU,
--                the convex interpolation of the source) and  16 r ≤ 16 z + 16 tD
--                (z ≥ r − tD),  16 Zₜ < 16 z + 16 δH + 4δ, that is Zₜ < z + δ(H + 1/4).
--  * `col-pin` : from  16 Z′ₜ ≤ 16 r + 2 + 16 tV  (Z′ₜ ≤ r + 1/8 + tV) and z ≥ r − tD,
--                16 Z′ₜ < 16 z + 4, that is Z′ₜ < z + 1/4.
-- The two strict inequalities are the premises of the product-loss implication of the
-- source at η = 1/4, at every scale t ≤ t₀, whatever the global rank N.  The rank
-- estimates themselves (dilation slope interval, convexity in the scale, the bound
-- exp x ≤ 1 + x + 2x² on |x| ≤ 1) are real analysis and are inputs, as is the
-- product-loss implication.  G3 and G4 stay open.
--
-- Source: R12/GLN campaign report §7 on Hadamard.lean (`defect_add_truncatedIndex_le`)
-- and `exists_gaussianRank_sum_loss_le` in the gln repository.
module Arithmetic.CommonScaleThreshold where

open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base as ℚ using (ℚ; _+_; _*_; -_; 0ℚ; 1ℚ; _≤_; _<_)
import Data.Rational.Properties as ℚ
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base as ℤ using (+_)
import Data.Integer.Properties as ℤ
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

private
  n : ℕ → ℚ
  n k = + k ℚ./ 1

  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = ℚ.nonNegative⁻¹ (a * b) {{ℚ.nonNeg*nonNeg⇒nonNeg a {{ℚ.nonNegative ha}} b {{ℚ.nonNegative hb}}}}

  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ {a} {b} ha hb = ℚ.nonNegative⁻¹ (a + b) {{ℚ.nonNeg+nonNeg⇒nonNeg a {{ℚ.nonNegative ha}} b {{ℚ.nonNegative hb}}}}

  mulL : ∀ {a x y} → 0ℚ ≤ a → x ≤ y → a * x ≤ a * y
  mulL {a} ha xy = ℚ.*-monoˡ-≤-nonNeg a {{ℚ.nonNegative ha}} xy

  0≤1 : 0ℚ ≤ 1ℚ
  0≤1 = ℚ.*≤* (ℤ.+≤+ z≤n)

  oneLe : 1ℚ ≤ n 32
  oneLe = ℚ.*≤* (ℤ.+≤+ (s≤s z≤n))

  n16≥0 : 0ℚ ≤ n 16
  n16≥0 = ℚ.*≤* (ℤ.+≤+ z≤n)

  id1 : ∀ c t S → c * ((1ℚ + S) * t) ≡ c * t + c * (t * S)
  id1 = solve-∀
  id2 : ∀ c t D U V → c * (t * (D + U + V)) ≡ (c * (t * D) + c * (t * U)) + c * (t * V)
  id2 = solve-∀

-- Linear cores of the two pins over abstract atoms.
rowlin : ∀ X r z Td P d Tu → 0ℚ ≤ d →
  X ≤ r + P + d + Tu → r ≤ z + Td → Td + Tu < d → X < z + P + (d + d + d + d)
rowlin X r z Td P d Tu d≥0 hX hr hs = begin-strict
  X ≤⟨ hX ⟩
  r + P + d + Tu ≤⟨ ℚ.+-monoˡ-≤ Tu (ℚ.+-monoˡ-≤ d (ℚ.+-monoˡ-≤ P hr)) ⟩
  (z + Td) + P + d + Tu ≡⟨ re z Td P d Tu ⟩
  (z + P + d) + (Td + Tu) <⟨ ℚ.+-monoʳ-< (z + P + d) hs ⟩
  z + P + d + d ≡⟨ re3 z P d ⟩
  z + P + (d + d)
    ≤⟨ ℚ.+-monoʳ-≤ (z + P) (ℚ.≤-trans (ℚ.≤-reflexive (sym (ℚ.+-identityʳ (d + d))))
         (ℚ.≤-trans (ℚ.+-monoʳ-≤ (d + d) (nn+ d≥0 d≥0)) (ℚ.≤-reflexive (re4 d)))) ⟩
  z + P + (d + d + d + d) ∎
  where open ℚ.≤-Reasoning
        re : ∀ a Td P d Tu → (a + Td) + P + d + Tu ≡ (a + P + d) + (Td + Tu)
        re = solve-∀
        re3 : ∀ a P d → a + P + d + d ≡ a + P + (d + d)
        re3 = solve-∀
        re4 : ∀ d → d + d + (d + d) ≡ d + d + d + d
        re4 = solve-∀

collin : ∀ X r z Td Tv d → d ≤ 1ℚ →
  X ≤ r + (1ℚ + 1ℚ) + Tv → r ≤ z + Td → Td + Tv < d → X < z + (1ℚ + 1ℚ + 1ℚ + 1ℚ)
collin X r z Td Tv d d≤1 hX hr hs = begin-strict
  X ≤⟨ hX ⟩
  r + (1ℚ + 1ℚ) + Tv ≤⟨ ℚ.+-monoˡ-≤ Tv (ℚ.+-monoˡ-≤ (1ℚ + 1ℚ) hr) ⟩
  (z + Td) + (1ℚ + 1ℚ) + Tv ≡⟨ re6 z Td (1ℚ + 1ℚ) Tv ⟩
  (z + (1ℚ + 1ℚ)) + (Td + Tv) <⟨ ℚ.+-monoʳ-< (z + (1ℚ + 1ℚ)) hs ⟩
  z + (1ℚ + 1ℚ) + d ≤⟨ ℚ.+-monoʳ-≤ (z + (1ℚ + 1ℚ)) d≤1 ⟩
  z + (1ℚ + 1ℚ) + 1ℚ
    ≤⟨ ℚ.+-monoʳ-≤ (z + (1ℚ + 1ℚ)) (ℚ.≤-trans (ℚ.≤-reflexive (sym (ℚ.+-identityʳ 1ℚ))) (ℚ.+-monoʳ-≤ 1ℚ 0≤1)) ⟩
  z + (1ℚ + 1ℚ) + (1ℚ + 1ℚ) ≡⟨ re7 z ⟩
  z + (1ℚ + 1ℚ + 1ℚ + 1ℚ) ∎
  where open ℚ.≤-Reasoning
        re6 : ∀ a Td c Tv → (a + Td) + c + Tv ≡ (a + c) + (Td + Tv)
        re6 = solve-∀
        re7 : ∀ a → a + (1ℚ + 1ℚ) + (1ℚ + 1ℚ) ≡ a + (1ℚ + 1ℚ + 1ℚ + 1ℚ)
        re7 = solve-∀

module _ (D U V H H₂ δ t t₀ r z Zt Zt′ : ℚ)
         (D≥0 : 0ℚ ≤ D) (U≥0 : 0ℚ ≤ U) (V≥0 : 0ℚ ≤ V) (H₂≥0 : 0ℚ ≤ H₂) (δ≥0 : 0ℚ ≤ δ)
         (0<t : 0ℚ < t) (t≤t₀ : t ≤ t₀)
         (δ-def : n 32 * ((1ℚ + H₂) * δ) ≤ 1ℚ)
         (t₀-def : n 16 * ((1ℚ + (D + U + V)) * t₀) ≤ δ)
         where
  open ℚ.≤-Reasoning
  S = D + U + V

  S≥0 : 0ℚ ≤ S
  S≥0 = nn+ (nn+ D≥0 U≥0) V≥0

  tS≥0 : 0ℚ ≤ t * S
  tS≥0 = nn* (ℚ.<⇒≤ 0<t) S≥0

  t-small : n 16 * (t * S) < δ
  t-small = begin-strict
    n 16 * (t * S)                      ≡⟨ sym (ℚ.+-identityˡ _) ⟩
    0ℚ + n 16 * (t * S)                 <⟨ ℚ.+-mono-<-≤ (ℚ.positive⁻¹ (n 16 * t) {{ℚ.pos*pos⇒pos (n 16) t {{ℚ.positive 0<t}}}}) (ℚ.≤-refl {n 16 * (t * S)}) ⟩
    n 16 * t + n 16 * (t * S)           ≡⟨ sym (id1 (n 16) t S) ⟩
    n 16 * ((1ℚ + S) * t)               ≤⟨ mulL n16≥0 (mulL (nn+ 0≤1 S≥0) t≤t₀) ⟩
    n 16 * ((1ℚ + S) * t₀)              ≤⟨ t₀-def ⟩
    δ ∎

  split : n 16 * (t * D) + n 16 * (t * U) < δ
  split = begin-strict
    n 16 * (t * D) + n 16 * (t * U)
      ≡⟨ sym (ℚ.+-identityʳ (n 16 * (t * D) + n 16 * (t * U))) ⟩
    (n 16 * (t * D) + n 16 * (t * U)) + 0ℚ
      ≤⟨ ℚ.+-monoʳ-≤ (n 16 * (t * D) + n 16 * (t * U)) (nn* n16≥0 (nn* (ℚ.<⇒≤ 0<t) V≥0)) ⟩
    (n 16 * (t * D) + n 16 * (t * U)) + n 16 * (t * V)
      ≡⟨ sym (id2 (n 16) t D U V) ⟩
    n 16 * (t * S)  <⟨ t-small ⟩
    δ ∎

  split′ : n 16 * (t * D) + n 16 * (t * V) < δ
  split′ = begin-strict
    n 16 * (t * D) + n 16 * (t * V)
      ≡⟨ sym (ℚ.+-identityʳ (n 16 * (t * D) + n 16 * (t * V))) ⟩
    (n 16 * (t * D) + n 16 * (t * V)) + 0ℚ
      ≤⟨ ℚ.+-monoʳ-≤ (n 16 * (t * D) + n 16 * (t * V)) (nn* n16≥0 (nn* (ℚ.<⇒≤ 0<t) U≥0)) ⟩
    (n 16 * (t * D) + n 16 * (t * V)) + n 16 * (t * U)
      ≡⟨ id4 (n 16) (t * D) (t * V) (t * U) ⟩
    n 16 * (t * D) + n 16 * (t * U) + n 16 * (t * V)
      ≡⟨ sym (id2 (n 16) t D U V) ⟩
    n 16 * (t * S)  <⟨ t-small ⟩
    δ ∎
    where id4 : ∀ c a b d → c * a + c * b + c * d ≡ c * a + c * d + c * b
          id4 = solve-∀

  -- δ ≤ 1
  δ≤1 : δ ≤ 1ℚ
  δ≤1 = begin
    δ ≤⟨ ℚ.≤-trans (ℚ.≤-reflexive (sym (ℚ.+-identityʳ δ))) (ℚ.≤-trans (ℚ.+-monoʳ-≤ δ (nn* H₂≥0 δ≥0)) (ℚ.≤-reflexive (sym (id5 H₂ δ)))) ⟩
    (1ℚ + H₂) * δ ≤⟨ ℚ.≤-trans (ℚ.≤-reflexive (sym (ℚ.*-identityˡ _))) (mulL′ ) ⟩
    n 32 * ((1ℚ + H₂) * δ) ≤⟨ δ-def ⟩
    1ℚ ∎
    where
      id5 : ∀ h d → (1ℚ + h) * d ≡ d + h * d
      id5 = solve-∀
      mulL′ : 1ℚ * ((1ℚ + H₂) * δ) ≤ n 32 * ((1ℚ + H₂) * δ)
      mulL′ = ℚ.*-monoʳ-≤-nonNeg ((1ℚ + H₂) * δ) {{ℚ.nonNegative (nn* (nn+ 0≤1 H₂≥0) δ≥0)}} oneLe

  -- Row pin, scaled by 16: Zₜ < z + δ(H + 1/4) from the scaled rank estimates.
  row-pin :
    n 16 * Zt ≤ n 16 * r + n 16 * (δ * H) + δ + n 16 * (t * U) →
    n 16 * r ≤ n 16 * z + n 16 * (t * D) →
    n 16 * Zt < n 16 * z + n 16 * (δ * H) + (δ + δ + δ + δ)
  row-pin hZ hz = rowlin (n 16 * Zt) (n 16 * r) (n 16 * z) (n 16 * (t * D)) (n 16 * (δ * H)) δ (n 16 * (t * U)) δ≥0 hZ hz split

  -- Column pin, scaled by 16: Z′ₜ < z + 1/4.
  col-pin :
    n 16 * Zt′ ≤ n 16 * r + (1ℚ + 1ℚ) + n 16 * (t * V) →
    n 16 * r ≤ n 16 * z + n 16 * (t * D) →
    n 16 * Zt′ < n 16 * z + (1ℚ + 1ℚ + 1ℚ + 1ℚ)
  col-pin hZ hz = collin (n 16 * Zt′) (n 16 * r) (n 16 * z) (n 16 * (t * D)) (n 16 * (t * V)) δ δ≤1 hZ hz split′
