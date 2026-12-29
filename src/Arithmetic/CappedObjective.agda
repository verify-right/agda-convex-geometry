{-# OPTIONS --safe --without-K #-}
-- Capped logarithmic objective for tables whose entries may vanish, and the
-- comparison bound (18) with an absolute floor.
--
-- Setting.  A table entry is `Val = Maybe ℤ`: `nothing` is the value 0 of a
-- scaled multiplicative function F, `just z` is F = exp(z) with z an integer
-- log (a scaled rational).  For a log upper bound U and a cap L ∈ ℕ put
--     ψ(z) = max(0, z − U + L)      ψ(nothing) = 0,
-- which is the report's max(−L, log F − U) shifted by L, so that the values
-- lie in ℕ and `Arithmetic.BoundedDescent.comparison` applies.
--
-- Results.
--  * `ψ-shift`    H_i ≤ G_i·exp(b) (`_≼[_]_`, which includes zeros) gives
--                 ψ(H_i) ≤ ψ(G_i) + b.
--  * `ψ-floor`    z − U + L ≤ ψ(just z).
--  * `floor-bound` ψ(G) ≤ ψ(H) + D and G = just g give either g ≤ D + (U − L)
--                 or H = just h with g ≤ h + D; that is
--                 F(G) ≤ exp(D) · max(F(H), exp(U − L)).
--  * `capped-comparison` (formula (18)): if Σψ(G) ≤ Σψ(H) + η and
--                 H_i ≼[b_i] G_i for i ≠ j, the floor bound holds for entry j with
--                 D = η + Σ_{i≠j} b_i.
--
-- Not proved.  The finite table reduction (17), the branching on vanishing
-- values and the polyhedral feasibility tests are not formalised here;
-- they need the tensor-rule relation as input.  This module constructs no
-- competitor tables or tensor extensions and does not resolve G3 or G4.
--
-- Source.  §8.1 of the G3/G4 finite models report.
module Arithmetic.CappedObjective where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _-_; _≤_)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Empty using (⊥)
open import Data.Vec.Base using (Vec; lookup; map; zipWith)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Arithmetic.BoundedDescent using (vsum; vexc; comparison)
open import Arithmetic.ResponseAveraging using (pos; pos-ge; pos-mono)

Val : Set
Val = Maybe ℤ

-- H ≤ G · exp(b), zero allowed on the left only unless G is zero too
_≼[_]_ : Val → ℕ → Val → Set
nothing ≼[ b ] G = ⊤′
  where open import Data.Unit.Base renaming (⊤ to ⊤′)
just h ≼[ b ] just g = h ≤ g + + b
just h ≼[ b ] nothing = ⊥

ψ : (U : ℤ) (L : ℕ) → Val → ℕ
ψ U L nothing = 0
ψ U L (just z) = pos (z - U + + L)

private
  shift-arith : ∀ h g b U L → h ≤ g + b → h - U + L ≤ (g - U + L) + b
  shift-arith h g b U L hle = ℤ.≤-trans (ℤ.+-monoˡ-≤ L (ℤ.≤-trans (ℤ.+-monoˡ-≤ (ℤ.- U) hle) (ℤ.≤-reflexive (comm1 g b U))))
                                       (ℤ.≤-reflexive (comm2 g b U L))
    where comm1 : ∀ g b U → g + b - U ≡ (g - U) + b
          comm1 = solve-∀
          comm2 : ∀ g b U L → (g - U) + b + L ≡ (g - U + L) + b
          comm2 = solve-∀

ψ-shift : ∀ U L b {H G} → H ≼[ b ] G → ψ U L H ℕ.≤ ψ U L G ℕ.+ b
ψ-shift U L b {nothing} {G} _ = ℕ.z≤n
ψ-shift U L b {just h} {just g} hle = pos-le {h - U + + L} {g - U + + L} (shift-arith h g (+ b) U (+ L) hle)
  where
    pos-le : ∀ {x y} → x ≤ y + + b → pos x ℕ.≤ pos y ℕ.+ b
    pos-le {x} {y} hx = pos-mono {x} {pos y ℕ.+ b}
      (ℤ.≤-trans hx (ℤ.≤-trans (ℤ.+-monoˡ-≤ (+ b) (pos-ge y)) (ℤ.≤-reflexive (sym (ℤ.pos-+ (pos y) b)))))
ψ-shift U L b {just h} {nothing} ()

ψ-floor : ∀ U L z → z - U + + L ≤ + ψ U L (just z)
ψ-floor U L z = pos-ge (z - U + + L)

private
  pos-cases : ∀ x → (x ≤ + 0 × pos x ≡ 0) ⊎ (x ≡ + pos x)
  pos-cases (+ zero) = inj₁ (ℤ.≤-refl , refl)
  pos-cases (+ suc n) = inj₂ refl
  pos-cases -[1+ n ] = inj₁ (ℤ.-≤+ , refl)

  back : ∀ g U l D → g - U + l ≤ D → g ≤ D + (U - l)
  back g U l D h = ℤ.≤-trans (ℤ.≤-reflexive (e g U l)) (ℤ.+-monoˡ-≤ (U - l) h)
    where e : ∀ g U l → g ≡ (g - U + l) + (U - l)
          e = solve-∀

  back2 : ∀ g U l D h → g - U + l ≤ D + (h - U + l) → g ≤ D + h
  back2 g U l D h hle = ℤ.≤-trans (ℤ.≤-reflexive (e g U l))
    (ℤ.≤-trans (ℤ.+-monoˡ-≤ (U - l) hle) (ℤ.≤-reflexive (e2 D h U l)))
    where e : ∀ g U l → g ≡ (g - U + l) + (U - l)
          e = solve-∀
          e2 : ∀ D h U l → D + (h - U + l) + (U - l) ≡ D + h
          e2 = solve-∀

-- either the cap or the other table dominates
floor-bound : ∀ U L D g H → ψ U L (just g) ℕ.≤ ψ U L H ℕ.+ D →
  (g ≤ + D + (U - + L)) ⊎ (∃ λ h → H ≡ just h × g ≤ + D + h)
floor-bound U L D g nothing hψ =
  inj₁ (back g U (+ L) (+ D) (ℤ.≤-trans (ψ-floor U L g) (ℤ.+≤+ hψ)))
floor-bound U L D g (just h) hψ with pos-cases (h - U + + L)
... | inj₁ (_ , z) = inj₁ (back g U (+ L) (+ D)
        (ℤ.≤-trans (ψ-floor U L g) (ℤ.+≤+ (ℕ.≤-trans hψ (ℕ.≤-reflexive (cong (ℕ._+ D) z))))))
... | inj₂ eq = inj₂ (h , refl , back2 g U (+ L) (+ D) h
        (ℤ.≤-trans (ψ-floor U L g)
          (ℤ.≤-trans (ℤ.+≤+ hψ)
            (ℤ.≤-reflexive (trans (ℤ.pos-+ (pos (h - U + + L)) D)
                                  (trans (ℤ.+-comm (+ pos (h - U + + L)) (+ D))
                                         (cong (λ z → + D + z) (sym eq))))))))

-- ψ applied entrywise
ψs : ∀ {m} → ℕ → Vec ℤ m → Vec Val m → Vec ℕ m
ψs L = zipWith (λ u x → ψ u L x)

-- formula (18)
capped-comparison : ∀ {m} (U : Vec ℤ m) (L : ℕ) (G H : Vec Val m) (b : Vec ℕ m) (j : Fin m) (η : ℕ) →
  vsum (ψs L U G) ℕ.≤ vsum (ψs L U H) ℕ.+ η →
  (∀ i → i ≢ j → lookup H i ≼[ lookup b i ] lookup G i) →
  ∀ g → lookup G j ≡ just g →
  (g ≤ + (η ℕ.+ vexc b j) + (lookup U j - + L)) ⊎ (∃ λ h → lookup H j ≡ just h × g ≤ + (η ℕ.+ vexc b j) + h)
capped-comparison U L G H b j η hΦ hrel g eq =
  floor-bound (lookup U j) L (η ℕ.+ vexc b j) g (lookup H j) (ℕ.≤-trans step (ℕ.≤-reflexive (ℕ.+-assoc (ψ (lookup U j) L (lookup H j)) η (vexc b j))))
  where
    open import Data.Vec.Properties using (lookup-zipWith)
    step : ψ (lookup U j) L (just g) ℕ.≤ ψ (lookup U j) L (lookup H j) ℕ.+ η ℕ.+ vexc b j
    step = ℕ.≤-trans (ℕ.≤-reflexive (cong (ψ (lookup U j) L) (sym eq)))
             (ℕ.≤-trans (ℕ.≤-reflexive (sym (lookup-zipWith (λ u x → ψ u L x) j U G)))
               (ℕ.≤-trans (comparison (ψs L U G) (ψs L U H) b j η hΦ rel)
                 (ℕ.≤-reflexive (cong (λ z → z ℕ.+ η ℕ.+ vexc b j) (lookup-zipWith (λ u x → ψ u L x) j U H)))))
      where
        rel : ∀ i → i ≢ j → lookup (ψs L U H) i ℕ.≤ lookup (ψs L U G) i ℕ.+ lookup b i
        rel i i≢j = ℕ.≤-trans (ℕ.≤-reflexive (lookup-zipWith (λ u x → ψ u L x) i U H))
                      (ℕ.≤-trans (ψ-shift (lookup U i) L (lookup b i) (hrel i i≢j))
                        (ℕ.≤-reflexive (cong (ℕ._+ lookup b i) (sym (lookup-zipWith (λ u x → ψ u L x) i U G)))))
