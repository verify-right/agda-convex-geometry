{-# OPTIONS --safe --without-K #-}
-- A simultaneous window for finitely many decreasing scores.
-- If z(k) samples the dilation R^(2k), the two endpoints trap every
-- normalized value at scale R^(2k+1)/t for 1/R ≤ t ≤ R.
-- Compare GeodesicFunctional.IsMinimal.isHomogeneous in
-- gln/GaussianModel/AbcAndZeta/Model/Geodesic/NormedPlane/Minimal.lean.
module Arithmetic.DilationWindow where

open import Data.Nat.Base using (ℕ; suc; zero; _≤_; _+_; _*_; z≤n)
import Data.Nat.Properties as N
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; lookup; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Relation.Nullary using (yes; no)
open import Arithmetic.BoundedDescent

private
  zeros : ∀ n → Vec ℕ n
  zeros zero = []
  zeros (suc n) = 0 ∷ zeros n

  except-zero : ∀ {n} (i : Fin n) → vexc (zeros n) i ≡ 0
  except-zero {suc n} F.zero = total n
    where
    total : ∀ k → vsum (zeros k) ≡ 0
    total zero = refl
    total (suc k) = total k
  except-zero (F.suc i) = except-zero i

module _ {m} (z : ℕ → Vec ℕ m)
         (down : ∀ k i → lookup (z (suc k)) i ≤ lookup (z k) i) (τ : ℕ) where
  private
    Φ : ℕ → ℕ
    Φ k = vsum (z k)
    spent : ℕ → Set
    spent k = Φ k + k * suc τ ≤ Φ 0
    stop : ℕ → Set
    stop k = Φ k ≤ Φ (suc k) + τ

    respond : ∀ k → spent k → Response spent Φ τ stop k
    respond k h with Φ k N.≤? (Φ (suc k) + τ)
    ... | yes le = terminal le
    ... | no gt = recursive (suc k) (N.≤-trans (N.≤-reflexive (sym (N.+-assoc (Φ (suc k)) (suc τ) (k * suc τ))))
      (N.≤-trans (N.+-monoˡ-≤ (k * suc τ) drop) h)) drop
      where
      drop : Φ (suc k) + suc τ ≤ Φ k
      drop = N.≤-trans (N.≤-reflexive (N.+-suc (Φ (suc k)) τ)) (N.≰⇒> gt)

    close : ∀ k → stop k → ∀ i → lookup (z k) i ≤ lookup (z (suc k)) i + τ
    close k h i = N.≤-trans (comparison (z k) (z (suc k)) (zeros m) i τ h
      (λ j _ → N.≤-trans (down k j) (N.m≤m+n _ _)))
      (N.≤-reflexive (trans (cong (_+_ (lookup (z (suc k)) i + τ)) (except-zero i)) (N.+-identityʳ _)))

  window : ∀ f → vsum (z 0) ≤ f * suc τ →
    ∃ λ k → k ≤ f × (∀ i x y → x ≤ lookup (z k) i → lookup (z (suc k)) i ≤ y → x ≤ y + τ)
  window f bound with descend spent Φ τ respond f 0 (N.≤-reflexive (N.+-identityʳ _)) bound
  ... | k , cost , h , _ = k ,
    N.*-cancelʳ-≤ k f (suc τ) (N.≤-trans (N.m+n≤o⇒n≤o (Φ k) cost) bound) ,
    λ i x y hi lo → N.≤-trans hi (N.≤-trans (close k h i) (N.+-monoˡ-≤ τ lo))
