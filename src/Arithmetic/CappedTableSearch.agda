{-# OPTIONS --safe --without-K #-}
-- Capped objective over the branches of the table reduction, and bisection on the cap.
--
-- Setting.  A table T assigns to each class either 0 (`nothing`) or exp z (`just z`);
-- `Arithmetic.TableReduction` reduces the rule system to finitely many linear
-- systems (`branches`), one per zero pattern σ and witness indices.  With the
-- cap offset c = U − L put
--     ψ(nothing) = 0,     ψ(just z) = max(0, z − c),     obj T = Σᵢ ψ(Tᵢ),
-- the rational form of the objective of `Arithmetic.CappedObjective` (there ψ takes
-- integer logs and c = U − L; the two are related by scaling and the relation is not
-- formalised here).
--
-- Results.
--  * `capped-or-refutation θ`: either a valid table has obj T ≤ θ, or every
--    branch carries a Farkas multiplier certificate for its system extended by
--    the rows  Σ_{i ∈ S ∩ σ} (zᵢ − c) ≤ θ  (S ranging over the 2ⁿ subsets), and then
--    no valid table has obj T ≤ θ.
--  * `bisect k`: from a valid table with obj ≤ hi, k halvings give an interval
--    [lo', hi'] of width (hi − lo)/2ᵏ with a valid table of obj ≤ hi' and, at lo',
--    either a table of obj ≤ lo' or a refutation of every valid table with obj ≤ lo'.
--
-- Proof idea.  Σᵢ max(0, aᵢ) = max_S Σ_{i∈S} aᵢ, so the bound obj ≤ θ is the
-- conjunction of 2ⁿ linear rows and needs no auxiliary variables.  The
-- dichotomy is `TableReduction.table-or-refutation` for the extended rows.
-- Bisection uses the dichotomy at each midpoint.
--
-- Scope.  The rule relation, the rows of the unit, product, wire and rule
-- data, and c, θ, lo, hi are inputs.  The search finds the optimum only up to
-- the final width, which does not decide attainment.  No tensor competitor is
-- built; G3 and G4 are not resolved, and the weighted-minor model does not
-- resolve unrestricted Gaussian frames.
--
-- Source.  §8.1 of the G3/G4 finite-models report (binary search on the cap);
-- Schrijver, Theory of Linear and Integer Programming, Cor. 7.1e for the Farkas step.
module Arithmetic.CappedTableSearch where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just; fromMaybe)
open import Data.Fin.Base using (Fin)
open import Data.List.Base as L using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻; map⁺; map⁻)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; zipWith)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; -_; _+_; _*_; _-_; _≤_; _<_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Arithmetic.FarkasComplete using (Row; row; Sat; dot)
import Arithmetic.FarkasMultipliers as FM
open import Arithmetic.TableReduction

sumQ : ∀ {n} → Vec ℚ n → ℚ
sumQ [] = 0ℚ
sumQ (x ∷ xs) = x + sumQ xs

module Cap {n : ℕ} (u : Fin n) (prods : List (Fin n × Fin n × Fin n))
           (wires : List (Fin n × ℚ)) (rules : List (Rule n)) (c : ℚ) where
  open Spec u prods wires rules

  -- ψ on a table entry and the objective of a table
  pick : ∀ q → Dec (c < q) → ℚ
  pick q (yes _) = q - c
  pick q (no _) = 0ℚ

  ψ : Maybe ℚ → ℚ
  ψ nothing = 0ℚ
  ψ (just q) = pick q (c Q.<? q)

  obj : Vec (Maybe ℚ) n → ℚ
  obj T = sumQ (V.map ψ T)

  -- objective of the table of a branch, by recursion on σ and z
  ob : ∀ {m} → Vec Bool m → Vec ℚ m → ℚ
  ob [] [] = 0ℚ
  ob (a ∷ σ) (w ∷ z) = ψ (mk a w) + ob σ z

  obj-table : ∀ (σ : Vec Bool n) z → obj (table σ z) ≡ ob σ z
  obj-table σ z = go σ z
    where go : ∀ {m} (σ : Vec Bool m) (z : Vec ℚ m) → sumQ (V.map ψ (zipWith mk σ z)) ≡ ob σ z
          go [] [] = refl
          go (a ∷ σ) (w ∷ z) = cong (ψ (mk a w) +_) (go σ z)

  -- the extraction σ = is-just T, z = fromMaybe 0 T used by `Spec.Complete`
  obj-extract : ∀ {m} (T : Vec (Maybe ℚ) m) → ob (V.map is-just T) (V.map (fromMaybe 0ℚ) T) ≡ sumQ (V.map ψ T)
  obj-extract [] = refl
  obj-extract (t ∷ T) = cong₂ _+_ (ψ-ext t) (obj-extract T)
    where ψ-ext : ∀ t → ψ (mk (is-just t) (fromMaybe 0ℚ t)) ≡ ψ t
          ψ-ext (just q) = refl
          ψ-ext nothing = refl

  ----------------------------------------------------------------------
  -- Subset rows

  coef : ∀ {m} → Vec Bool m → Vec Bool m → Vec ℚ m
  coef = zipWith (λ a b → if a ∧ b then 1ℚ else 0ℚ)

  cnt : ∀ {m} → Vec Bool m → Vec Bool m → ℚ
  cnt σ s = sumQ (coef σ s)

  -- Σ_{i ∈ S ∩ σ} (zᵢ − c)
  sub : ∀ {m} → Vec Bool m → Vec Bool m → Vec ℚ m → ℚ
  sub [] [] [] = 0ℚ
  sub (a ∷ σ) (b ∷ s) (w ∷ z) = (if a ∧ b then w - c else 0ℚ) + sub σ s z

  dot-coef : ∀ {m} (σ s : Vec Bool m) z → dot (coef σ s) z ≡ sub σ s z + cnt σ s * c
  dot-coef [] [] [] = sym (z0 c)
    where z0 : ∀ c → 0ℚ + 0ℚ * c ≡ 0ℚ
          z0 = solve-∀
  dot-coef (a ∷ σ) (b ∷ s) (w ∷ z) = go a b
    where
      rest : ℚ
      rest = dot (coef σ s) z
      ih : rest ≡ sub σ s z + cnt σ s * c
      ih = dot-coef σ s z
      go : ∀ a b → dot (coef (a ∷ σ) (b ∷ s)) (w ∷ z) ≡ sub (a ∷ σ) (b ∷ s) (w ∷ z) + cnt (a ∷ σ) (b ∷ s) * c
      go true true = trans (cong (1ℚ * w +_) ih) (aux1 w (sub σ s z) (cnt σ s) c)
        where aux1 : ∀ w x k c → 1ℚ * w + (x + k * c) ≡ (w - c + x) + (1ℚ + k) * c
              aux1 = solve-∀
      go true false = trans (cong (0ℚ * w +_) ih) (aux0 w (sub σ s z) (cnt σ s) c)
        where aux0 : ∀ w x k c → 0ℚ * w + (x + k * c) ≡ (0ℚ + x) + (0ℚ + k) * c
              aux0 = solve-∀
      go false b = trans (cong (0ℚ * w +_) ih) (aux0 w (sub σ s z) (cnt σ s) c)
        where aux0 : ∀ w x k c → 0ℚ * w + (x + k * c) ≡ (0ℚ + x) + (0ℚ + k) * c
              aux0 = solve-∀

  capRow : ℚ → ∀ {m} → Vec Bool m → Vec Bool m → Row m
  capRow θ σ s = row (coef σ s) (θ + cnt σ s * c)

  capRows : Vec Bool n → ℚ → List (Row n)
  capRows σ θ = map (capRow θ σ) (allBools n)

  private
    cancel : ∀ p q k → p + k ≤ q + k → p ≤ q
    cancel p q k h = Q.≤-trans (Q.≤-reflexive (back p k)) (Q.≤-trans (Q.+-mono-≤ h (Q.≤-refl {(- k)})) (Q.≤-reflexive (fwd q k)))
      where back : ∀ p k → p ≡ (p + k) + (- k)
            back = solve-∀
            fwd : ∀ q k → (q + k) + (- k) ≡ q
            fwd = solve-∀

  sat-cap : ∀ θ (σ s : Vec Bool n) z → Sat z (capRow θ σ s) → sub σ s z ≤ θ
  sat-cap θ σ s z h = cancel _ _ (cnt σ s * c) (Q.≤-trans (Q.≤-reflexive (sym (dot-coef σ s z))) h)

  sat-cap′ : ∀ θ (σ s : Vec Bool n) z → sub σ s z ≤ θ → Sat z (capRow θ σ s)
  sat-cap′ θ σ s z h = Q.≤-trans (Q.≤-reflexive (dot-coef σ s z)) (Q.+-mono-≤ h (Q.≤-refl {cnt σ s * c}))

  -- every subset sum is at most the objective, and one subset attains it
  private
    nonpos : ∀ w → w ≤ c → w - c ≤ 0ℚ
    nonpos w h = Q.≤-trans (Q.+-monoˡ-≤ (- c) h) (Q.≤-reflexive (cancelc c))
      where cancelc : ∀ c → c + (- c) ≡ 0ℚ
            cancelc = solve-∀
    nonneg : ∀ w → c ≤ w → 0ℚ ≤ w - c
    nonneg w h = Q.≤-trans (Q.≤-reflexive (sym (cancelc c))) (Q.+-monoˡ-≤ (- c) h)
      where cancelc : ∀ c → c + (- c) ≡ 0ℚ
            cancelc = solve-∀

  sub≤ob : ∀ {m} (σ s : Vec Bool m) z → sub σ s z ≤ ob σ z
  sub≤ob [] [] [] = Q.≤-refl
  sub≤ob (a ∷ σ) (b ∷ s) (w ∷ z) = Q.+-mono-≤ (el a b) (sub≤ob σ s z)
    where
      elT : ∀ d → w - c ≤ pick w d
      elT (yes _) = Q.≤-refl
      elT (no ¬lt) = nonpos w (Q.≮⇒≥ ¬lt)
      elF : ∀ d → 0ℚ ≤ pick w d
      elF (yes lt) = nonneg w (Q.<⇒≤ lt)
      elF (no _) = Q.≤-refl
      el : ∀ a b → (if a ∧ b then w - c else 0ℚ) ≤ ψ (mk a w)
      el true true = elT (c Q.<? w)
      el true false = elF (c Q.<? w)
      el false b = Q.≤-refl

  attain : ∀ {m} (σ : Vec Bool m) z → ∃ λ s → sub σ s z ≡ ob σ z
  attain [] [] = [] , refl
  attain (a ∷ σ) (w ∷ z) with attain σ z
  ... | s , e = does (c Q.<? w) ∷ s , cong₂ _+_ (el a) e
    where pif : ∀ d → (if does d then w - c else 0ℚ) ≡ pick w d
          pif (yes _) = refl
          pif (no _) = refl
          el : ∀ a → (if a ∧ does (c Q.<? w) then w - c else 0ℚ) ≡ ψ (mk a w)
          el true = pif (c Q.<? w)
          el false = refl

  -- rows of a branch, with the capped objective
  capSystem : Vec Bool n → List ℕ → ℚ → List (Row n)
  capSystem σ ws θ = system σ ws ++ capRows σ θ

  cap-sound : ∀ θ (σ : Vec Bool n) z → All (Sat z) (capRows σ θ) → ob σ z ≤ θ
  cap-sound θ σ z h with attain σ z
  ... | s , e = subst (_≤ θ) e (sat-cap θ σ s z (All.lookup (map⁻ h) (∈-allBools s)))

  cap-complete : ∀ θ (σ : Vec Bool n) z → ob σ z ≤ θ → All (Sat z) (capRows σ θ)
  cap-complete θ σ z h = map⁺ (All.universal (λ s → sat-cap′ θ σ s z (Q.≤-trans (sub≤ob σ s z) h)) (allBools n))

  ----------------------------------------------------------------------
  -- Dichotomy at a fixed cap

  Witness : ℚ → Set
  Witness θ = ∃ λ T → Valid T × obj T ≤ θ

  Cert : ℚ → Set
  Cert θ = All (λ { (σ , ws) → FM.Certificate (capSystem σ ws θ) }) branches

  Refuted : ℚ → Set
  Refuted θ = ∀ T → Valid T → obj T ≤ θ → ⊥

  private
    member-complete : ∀ T → Valid T →
      ∃ λ ws → (Complete.σ T , ws) ∈ branches × All (Sat (Complete.z T)) (system (Complete.σ T) ws)
    member-complete T (hu , hp , hw , hr) with Complete.rus-complete T rules hr
    ... | ws , m , sats =
      ws , ∈-prodL (∈-allBools (Complete.σ T)) m ,
      ++⁺ (Complete.unit-complete T hu) (++⁺ (Complete.prs-complete T prods hp) (++⁺ (Complete.wis-complete T wires hw) sats))

    lookup-cert : ∀ {A : Set} {Q : A → Set} {a bs} → a ∈ bs → All Q bs → Q a
    lookup-cert m h = All.lookup h m

  cert⇒refuted : ∀ θ → Cert θ → Refuted θ
  cert⇒refuted θ certs T v le with member-complete T v
  ... | ws , m , sat =
    FM.certificate-excludes-solution (capSystem σ ws θ) (lookup-cert m certs) z
      (++⁺ sat (cap-complete θ σ z (subst (_≤ θ) (sym (obj-extract T)) le)))
    where σ = Complete.σ T
          z = Complete.z T

  -- Either a valid table has objective ≤ θ, or every branch is refuted by multipliers.
  capped-or-refutation : ∀ θ → Witness θ ⊎ (Cert θ × Refuted θ)
  capped-or-refutation θ with search {P = λ { (σ , ws) → ∃ λ z → All (Sat z) (capSystem σ ws θ) }}
                                     {Q = λ { (σ , ws) → FM.Certificate (capSystem σ ws θ) }}
                                     branches (λ { (σ , ws) → FM.farkas-multipliers (capSystem σ ws θ) })
  ... | inj₁ ((σ , ws) , _ , z , sat) with ++⁻ (system σ ws) sat
  ...   | s₁ , s₂ = inj₁ (table σ z , soundness σ ws z s₁ , subst (_≤ θ) (sym (obj-table σ z)) (cap-sound θ σ z s₂))
  capped-or-refutation θ | inj₂ certs = inj₂ (certs , cert⇒refuted θ certs)

  witness-mono : ∀ {θ θ′} → θ ≤ θ′ → Witness θ → Witness θ′
  witness-mono le (T , v , h) = T , v , Q.≤-trans h le

  ----------------------------------------------------------------------
  -- Bisection on the cap

  halfPow : ℕ → ℚ
  halfPow zero = 1ℚ
  halfPow (suc k) = ½ * halfPow k

  private
    mid : ℚ → ℚ → ℚ
    mid lo hi = lo + (hi - lo) * ½

    0≤half : ∀ {x} → 0ℚ ≤ x → 0ℚ ≤ x * ½
    0≤half {x} h = Q.nonNegative⁻¹ (x * ½) {{Q.nonNeg*nonNeg⇒nonNeg x {{nonNegative h}} ½ {{_}}}}

    0≤sub : ∀ {lo hi} → lo ≤ hi → 0ℚ ≤ hi - lo
    0≤sub {lo} {hi} h = Q.≤-trans (Q.≤-reflexive (sym (cancel′ lo))) (Q.+-monoˡ-≤ (- lo) h)
      where cancel′ : ∀ x → x + (- x) ≡ 0ℚ
            cancel′ = solve-∀

    lo≤mid : ∀ lo hi → lo ≤ hi → lo ≤ mid lo hi
    lo≤mid lo hi h = Q.≤-trans (Q.≤-reflexive (sym (id+ lo))) (Q.+-monoʳ-≤ lo (0≤half (0≤sub h)))
      where id+ : ∀ x → x + 0ℚ ≡ x
            id+ = solve-∀

    mid≤hi : ∀ lo hi → lo ≤ hi → mid lo hi ≤ hi
    mid≤hi lo hi h = Q.≤-trans (Q.≤-reflexive (sym (id+ (mid lo hi))))
      (Q.≤-trans (Q.+-monoʳ-≤ (mid lo hi) (0≤half (0≤sub h))) (Q.≤-reflexive (eq lo hi)))
      where id+ : ∀ x → x + 0ℚ ≡ x
            id+ = solve-∀
            eq : ∀ lo hi → (lo + (hi - lo) * ½) + (hi - lo) * ½ ≡ hi
            eq = solve-∀

    wid₀ : ∀ lo hi → hi - lo ≡ (hi - lo) * 1ℚ
    wid₀ = solve-∀

    widL : ∀ lo hi h → (mid lo hi - lo) * h ≡ (hi - lo) * (½ * h)
    widL = solve-∀

    widR : ∀ lo hi h → (hi - mid lo hi) * h ≡ (hi - lo) * (½ * h)
    widR = solve-∀

  Out : ℕ → ℚ → ℚ → Set
  Out k lo hi = ∃ λ lo′ → ∃ λ hi′ →
    lo ≤ lo′ × lo′ ≤ hi′ × hi′ ≤ hi × hi′ - lo′ ≡ (hi - lo) * halfPow k × Witness hi′ × (Witness lo′ ⊎ Cert lo′)

  private
    go : ∀ k lo hi → lo ≤ hi → Witness hi → (Witness lo ⊎ Cert lo) → Out k lo hi
    go zero lo hi h wh ls = lo , hi , Q.≤-refl , h , Q.≤-refl , wid₀ lo hi , wh , ls
    go (suc k) lo hi h wh ls with capped-or-refutation (mid lo hi)
    ... | inj₁ wm with go k lo (mid lo hi) (lo≤mid lo hi h) wm ls
    ...   | lo′ , hi′ , a , b , d , w , wh′ , ls′ =
            lo′ , hi′ , a , b , Q.≤-trans d (mid≤hi lo hi h) , trans w (widL lo hi (halfPow k)) , wh′ , ls′
    go (suc k) lo hi h wh ls | inj₂ (cm , _) with go k (mid lo hi) hi (mid≤hi lo hi h) wh (inj₂ cm)
    ...   | lo′ , hi′ , a , b , d , w , wh′ , ls′ =
            lo′ , hi′ , Q.≤-trans (lo≤mid lo hi h) a , b , d , trans w (widR lo hi (halfPow k)) , wh′ , ls′

  -- k halvings of [lo, hi], given a valid table with objective ≤ hi
  bisect : ∀ k lo hi → lo ≤ hi → Witness hi → Out k lo hi
  bisect k lo hi h wh = go k lo hi h wh (lift (capped-or-refutation lo))
    where lift : Witness lo ⊎ (Cert lo × Refuted lo) → Witness lo ⊎ Cert lo
          lift (inj₁ w) = inj₁ w
          lift (inj₂ (c , _)) = inj₂ c
