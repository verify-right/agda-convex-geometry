{-# OPTIONS --safe --without-K #-}
-- Averaging over a box cancels a one-step translation up to W/L.
--
-- Statement.  Let g : ℕ^d → ℤ have range width W: g(k) − g(k′) ≤ W for all k, k′
-- (g(k) models f(R₁^k₁ … R_d^k_d i) for commuting transformations R_j).  Write
-- S g = Σ_{k ∈ [0,L)^d} g(k) for the grid sum, so the average is S g / L^d.
-- For every coordinate j and g′(k) = g(k + e_j),
--     L · (S g′ − S g) ≤ L^d · W      and      L · (S g − S g′) ≤ L^d · W,
-- that is |avg g′ − avg g| ≤ W / L  (`box-cancellation`, formula (14) of the source).
--
-- Proof idea.  Along coordinate j the two grid sums differ by the end terms of a
-- telescoping sum, g at L minus g at 0, which is at most W; there are L^(d−1) lines.
-- No inverse and no invariant mean is used.  Induction on d.
--
-- Source.  Finite symmetry averaging, §7.1 of the G3/G4 finite models report; it
-- replaces the invariant generalized limit of abc-lean
-- (Filter.exists_isGeneralizedLimit_nonneg_invariant) on finitely many tests.
-- The result is about numbers; no rank family or tensor response is constructed.
module Arithmetic.BoxAveraging where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_; _≤_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; updateAt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.GridSecondDifference

private
  r-sub : ∀ a b → a - b ≡ a + (ℤ.- 1ℤ) * b
  r-sub = solve-∀
  lem1 : ∀ a b c → a - b ≡ (a + c) - b - c
  lem1 = solve-∀
  lem2 : ∀ b n c → (b + n) - b - c ≡ n - c
  lem2 = solve-∀
  lem3 : ∀ x y w → x * (y * w) ≡ (x * y) * w
  lem3 = solve-∀
  neg-diff : ∀ a b → a - b ≡ (ℤ.- b) - (ℤ.- a)
  neg-diff = solve-∀
  swap-step : ∀ a c d → a + c + d ≡ (a + d) + c
  swap-step = solve-∀

-- Σ_{t<n} f(t+1) − Σ_{t<n} f(t) = f(n) − f(0)
Σ<-shift : ∀ n f → Σ< n (λ t → f (suc t)) + f 0 ≡ Σ< n f + f n
Σ<-shift zero f = refl
Σ<-shift (suc n) f =
  trans (swap-step (Σ< n (λ t → f (suc t))) (f (suc n)) (f 0))
        (cong (_+ f (suc n)) (Σ<-shift n f))

Σ<-shift-diff : ∀ n f → Σ< n (λ t → f (suc t)) - Σ< n f ≡ f n - f 0
Σ<-shift-diff n f = trans (lem1 (Σ< n (λ t → f (suc t))) (Σ< n f) (f 0))
  (trans (cong (λ z → z - Σ< n f - f 0) (Σ<-shift n f)) (lem2 (Σ< n f) (f n) (f 0)))

Σ<-sub : ∀ n f h → Σ< n (λ t → f t - h t) ≡ Σ< n f - Σ< n h
Σ<-sub n f h = trans (Σ<-cong n (λ t → r-sub (f t) (h t)))
  (trans (Σ<-add n f (λ t → (ℤ.- 1ℤ) * h t))
         (trans (cong (λ z → Σ< n f + z) (Σ<-scale n (ℤ.- 1ℤ) h)) (sym (r-sub (Σ< n f) (Σ< n h)))))

module Box (N : ℕ) where
  open Grid N

  Gsum-sub : ∀ b F H → Gsum b (λ j → F j - H j) ≡ Gsum b F - Gsum b H
  Gsum-sub b F H = trans (Gsum-cong b (λ j → r-sub (F j) (H j)))
    (trans (Gsum-add b F (λ j → (ℤ.- 1ℤ) * H j))
           (trans (cong (λ z → Gsum b F + z) (Gsum-scale b (ℤ.- 1ℤ) H)) (sym (r-sub (Gsum b F) (Gsum b H)))))

  scale-N : ∀ b W → + N * (+ (N ℕ.^ b) * W) ≡ + (N ℕ.^ suc b) * W
  scale-N b W = trans (lem3 (+ N) (+ (N ℕ.^ b)) W) (cong (_* W) (sym (ℤ.pos-* N (N ℕ.^ b))))

  -- L · (S g′ − S g) ≤ L^d · W
  box-up : ∀ d (j : Fin d) (g : Vec ℕ d → ℤ) W → (∀ k k′ → g k - g k′ ≤ + W) →
    + N * (Gsum d (λ k → g (updateAt k j suc)) - Gsum d g) ≤ + (N ℕ.^ d) * + W
  box-up (suc b) zero g W wid = ℤ.≤-trans (ℤ.*-monoˡ-≤-nonNeg (+ N) inner) (ℤ.≤-reflexive (scale-N b (+ W)))
    where
      line : ∀ js → Σ< N (λ t → g (suc t ∷ js)) - Σ< N (λ t → g (t ∷ js)) ≤ + W
      line js = ℤ.≤-trans (ℤ.≤-reflexive (Σ<-shift-diff N (λ t → g (t ∷ js)))) (wid (N ∷ js) (0 ∷ js))
      inner : Gsum (suc b) (λ k → g (updateAt k zero suc)) - Gsum (suc b) g ≤ + (N ℕ.^ b) * + W
      inner = ℤ.≤-trans
        (ℤ.≤-reflexive (sym (Gsum-sub b (λ js → Σ< N (λ t → g (suc t ∷ js))) (λ js → Σ< N (λ t → g (t ∷ js))))))
        (ℤ.≤-trans (Gsum-mono b line) (ℤ.≤-reflexive (Gsum-const b (+ W))))
  box-up (suc b) (suc j) g W wid = ℤ.≤-trans (ℤ.≤-reflexive eq) (ℤ.≤-trans bound (ℤ.≤-reflexive (trans (Σ<-const N _) (scale-N b (+ W)))))
    where
      gt : ℕ → Vec ℕ b → ℤ
      gt t ks = g (t ∷ ks)
      eq : + N * (Gsum (suc b) (λ k → g (updateAt k (suc j) suc)) - Gsum (suc b) g)
           ≡ Σ< N (λ t → + N * (Gsum b (λ ks → gt t (updateAt ks j suc)) - Gsum b (gt t)))
      eq = trans (cong (λ z → + N * z)
                  (trans (cong₂ _-_ (Gsum-Σ b N (λ t ks → gt t (updateAt ks j suc))) (Gsum-Σ b N gt))
                         (sym (Σ<-sub N _ _))))
                 (sym (Σ<-scale N (+ N) _))
      bound : Σ< N (λ t → + N * (Gsum b (λ ks → gt t (updateAt ks j suc)) - Gsum b (gt t))) ≤ Σ< N (λ _ → + (N ℕ.^ b) * + W)
      bound = Σ<-mono N (λ t → box-up b j (gt t) W (λ k k′ → wid (t ∷ k) (t ∷ k′)))

  -- the bound in the other direction
  box-down : ∀ d (j : Fin d) (g : Vec ℕ d → ℤ) W → (∀ k k′ → g k - g k′ ≤ + W) →
    + N * (Gsum d g - Gsum d (λ k → g (updateAt k j suc))) ≤ + (N ℕ.^ d) * + W
  box-down d j g W wid =
    ℤ.≤-trans
      (ℤ.≤-reflexive (cong (λ z → + N * z)
        (trans (sym (neg2 (Gsum d g) (Gsum d (λ k → g (updateAt k j suc)))))
               (cong₂ _-_ (sym (Gsum-scale d (ℤ.- 1ℤ) (λ k → g (updateAt k j suc)))) (sym (Gsum-scale d (ℤ.- 1ℤ) g))))))
      (box-up d j (λ k → (ℤ.- 1ℤ) * g k) W (λ k k′ → ℤ.≤-trans (ℤ.≤-reflexive (neg-pair (g k) (g k′))) (wid k′ k)))
    where
      neg-pair : ∀ a b → (ℤ.- 1ℤ) * a - (ℤ.- 1ℤ) * b ≡ b - a
      neg-pair = solve-∀
      neg2 : ∀ a b → (ℤ.- 1ℤ) * b - (ℤ.- 1ℤ) * a ≡ a - b
      neg2 = solve-∀
