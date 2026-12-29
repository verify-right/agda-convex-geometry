{-# OPTIONS --safe --without-K #-}
-- Bounded descent on a finite sum of integer scaled test values, and the
-- comparison inequality it yields.
--
-- Setting.  A table G has m scaled test values z_j(G) ∈ ℕ and total
-- Φ(G) = Σ_j z_j(G).  A step size τ+1 ≥ 1 is fixed.
--
-- Results.
--  * `descend`.  Suppose every admissible G has a `Response`: either G is
--    `terminal`, or there is an admissible competitor H with
--    Φ(H) + (τ+1) ≤ Φ(G).  If Φ(G) ≤ f·(τ+1), then within k ≤ f steps one
--    reaches an admissible terminal G′ with Φ(G′) + k(τ+1) ≤ Φ(G).
--  * `finite-minimiser`.  If the competitors form a finite list L, the
--    response is computed by search: terminal means Φ(G) ≤ Φ(H) + τ for all H in L.
--  * `comparison` (formula (1) of the source).  If Φ(G) ≤ Φ(H) + η and
--    z_i(H) ≤ z_i(G) + b_i for all i ≠ j, then
--    z_j(G) ≤ z_j(H) + η + Σ_{i≠j} b_i.
--
-- What is not proved.  The response is an input.  A response that supplies one
-- terminal approximate competitor H, without a response for H itself, does not
-- allow the recursion (`descend` needs `Adm H`).  This module does not construct
-- competitor tensor functionals or tensor extensions, and resolves neither G3
-- nor G4.
--
-- Source.  Finite descent paragraph of §2.1 and formula (1) of the G3/G4 finite
-- models report; the sums replace the minimisation of Φ over a compact family
-- (abc-lean, src/New/Model/Geodesic/NormedPlane/Minimal.lean).
module Arithmetic.BoundedDescent where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_)
import Data.Nat.Properties as ℕ
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Descent with a response contract

module _ {T : Set} (Adm : T → Set) (Φ : T → ℕ) (τ : ℕ) where

  -- The response at G: terminal, or a recursive competitor that is
  -- itself admissible and lowers Φ by at least τ+1.
  data Response (Terminal : T → Set) (G : T) : Set where
    terminal  : Terminal G → Response Terminal G
    recursive : ∀ H → Adm H → Φ H + suc τ ≤ Φ G → Response Terminal G

  private
    assoc-swap : ∀ a k s → a + (s + k) ≡ (a + k) + s
    assoc-swap = solve-∀

  descend : ∀ {Terminal} → (∀ G → Adm G → Response Terminal G) →
    ∀ f G → Adm G → Φ G ≤ f * suc τ →
    ∃ λ G′ → Adm G′ × Terminal G′ × ∃ λ k → k ≤ f × Φ G′ + k * suc τ ≤ Φ G
  descend resp f G aG bound with resp G aG
  ... | terminal t = G , aG , t , 0 , ℕ.z≤n , ℕ.≤-reflexive (ℕ.+-identityʳ (Φ G))
  descend resp zero G aG bound | recursive H aH dec =
    ⊥-elim (ℕ.n≮0 (ℕ.≤-trans (ℕ.m≤n+m (suc τ) (Φ H)) (ℕ.≤-trans dec bound)))
  descend resp (suc f) G aG bound | recursive H aH dec
    with descend resp f H aH
           (ℕ.+-cancelˡ-≤ (suc τ) _ _
              (ℕ.≤-trans (ℕ.≤-trans (ℕ.≤-reflexive (ℕ.+-comm (suc τ) (Φ H))) dec) bound))
  ... | G′ , aG′ , t , k , k≤f , dec′ =
    G′ , aG′ , t , suc k , ℕ.s≤s k≤f ,
    ℕ.≤-trans (ℕ.≤-reflexive (assoc-swap (Φ G′) (k * suc τ) (suc τ)))
      (ℕ.≤-trans (ℕ.+-monoˡ-≤ (suc τ) dec′) dec)

------------------------------------------------------------------------
-- A finite list of competitors: the response is computed by search

module _ {T : Set} (Φ : T → ℕ) (τ : ℕ) (L : List T) where

  Minimal : T → Set
  Minimal G = All (λ H → Φ G < Φ H + suc τ) L

  search : ∀ G → Minimal G ⊎ ∃ λ H → H ∈ L × Φ H + suc τ ≤ Φ G
  search G = go L (λ H h → h)
    where
      go : ∀ M → (∀ H → H ∈ M → H ∈ L) →
        All (λ H → Φ G < Φ H + suc τ) M ⊎ ∃ λ H → H ∈ L × Φ H + suc τ ≤ Φ G
      go [] sub = inj₁ []
      go (H ∷ M) sub with Φ H + suc τ ℕ.≤? Φ G
      ... | yes d = inj₂ (H , sub H (here refl) , d)
      ... | no ¬d with go M (λ K k → sub K (there k))
      ...   | inj₁ ok = inj₁ (ℕ.≰⇒> ¬d ∷ ok)
      ...   | inj₂ w = inj₂ w

  response : ∀ G → Response (_∈ L) Φ τ Minimal G
  response G with search G
  ... | inj₁ m = terminal m
  ... | inj₂ (H , h , d) = recursive H h d

  -- Starting from a listed table with Φ ≤ f(τ+1), descent ends at a listed
  -- table that is τ-minimal in L, after at most f steps.
  finite-minimiser : ∀ f G → G ∈ L → Φ G ≤ f * suc τ →
    ∃ λ G′ → G′ ∈ L × Minimal G′ × ∃ λ k → k ≤ f × Φ G′ + k * suc τ ≤ Φ G
  finite-minimiser f G g b = descend (_∈ L) Φ τ (λ H _ → response H) f G g b

------------------------------------------------------------------------
-- The comparison inequality (1)

vsum : ∀ {m} → Vec ℕ m → ℕ
vsum [] = 0
vsum (x ∷ xs) = x + vsum xs

-- the sum of all entries except the j-th
vexc : ∀ {m} → Vec ℕ m → Fin m → ℕ
vexc (x ∷ xs) zero = vsum xs
vexc (x ∷ xs) (suc i) = x + vexc xs i

private
  sw1 : ∀ x l e → x + (l + e) ≡ l + (x + e)
  sw1 = solve-∀
  sw2 : ∀ y z a b → y + z + (a + b) ≡ (y + a) + (z + b)
  sw2 = solve-∀
  sw3 : ∀ l g b η → (l + (g + b)) + η ≡ (l + η + b) + g
  sw3 = solve-∀

vsum-split : ∀ {m} (v : Vec ℕ m) j → vsum v ≡ lookup v j + vexc v j
vsum-split (x ∷ xs) zero = refl
vsum-split (x ∷ xs) (suc j) = trans (cong (x +_) (vsum-split xs j)) (sw1 x (lookup xs j) (vexc xs j))

vsum-mono : ∀ {m} (u v w : Vec ℕ m) →
  (∀ i → lookup u i ≤ lookup v i + lookup w i) → vsum u ≤ vsum v + vsum w
vsum-mono [] [] [] h = ℕ.≤-refl
vsum-mono (x ∷ u) (y ∷ v) (z ∷ w) h =
  ℕ.≤-trans (ℕ.+-mono-≤ (h zero) (vsum-mono u v w (λ i → h (suc i))))
            (ℕ.≤-reflexive (sw2 y z (vsum v) (vsum w)))

vexc-mono : ∀ {m} (u v w : Vec ℕ m) (j : Fin m) →
  (∀ i → i ≢ j → lookup u i ≤ lookup v i + lookup w i) → vexc u j ≤ vexc v j + vexc w j
vexc-mono (x ∷ u) (y ∷ v) (z ∷ w) zero h = vsum-mono u v w (λ i → h (suc i) (λ ()))
vexc-mono (x ∷ u) (y ∷ v) (z ∷ w) (suc j) h =
  ℕ.≤-trans (ℕ.+-mono-≤ (h zero (λ ())) (vexc-mono u v w j (λ i i≢j → h (suc i) (λ { refl → i≢j refl }))))
            (ℕ.≤-reflexive (sw2 y z (vexc v j) (vexc w j)))

-- Φ(G) ≤ Φ(H) + η and z_i(H) ≤ z_i(G) + b_i for i ≠ j give
-- z_j(G) ≤ z_j(H) + η + Σ_{i≠j} b_i.
comparison : ∀ {m} (zG zH b : Vec ℕ m) (j : Fin m) (η : ℕ) →
  vsum zG ≤ vsum zH + η →
  (∀ i → i ≢ j → lookup zH i ≤ lookup zG i + lookup b i) →
  lookup zG j ≤ lookup zH j + η + vexc b j
comparison zG zH b j η tot loc = ℕ.+-cancelʳ-≤ (vexc zG j) _ _ final
  where
    step : vexc zH j ≤ vexc zG j + vexc b j
    step = vexc-mono zH zG b j loc
    final : lookup zG j + vexc zG j ≤ (lookup zH j + η + vexc b j) + vexc zG j
    final = ℕ.≤-trans (ℕ.≤-reflexive (sym (vsum-split zG j)))
      (ℕ.≤-trans tot
        (ℕ.≤-trans (ℕ.≤-reflexive (cong (_+ η) (vsum-split zH j)))
          (ℕ.≤-trans (ℕ.+-monoˡ-≤ η (ℕ.+-monoʳ-≤ (lookup zH j) step))
            (ℕ.≤-reflexive (sw3 (lookup zH j) (vexc zG j) (vexc b j) η)))))
