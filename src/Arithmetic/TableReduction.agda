{-# OPTIONS --safe --without-K #-}
-- Finite table reduction: branching on vanishing values.
--
-- A table assigns to each of n classes either 0 (`nothing`) or exp z (`just z`).
-- A specification lists
--   * a unit class with value 1,
--   * products (a,b,c): F(c) = F(a) F(b)  (nonzero exactly when both factors are),
--   * wires (c,ℓ): F(c) = exp ℓ, with ℓ rational,
--   * rules (a,x,B): F(a) e^{-x} ≤ max_{(b,y) ∈ B} F(b) e^{-y}, the empty maximum being 0.
--
-- Results.
--  * `soundness`: a solution of the linear system of a branch (a support σ and
--    a witness index per rule) gives a valid table.
--  * `completeness`: every valid table is realised by a branch in the finite
--    list `branches`.
--  * `table-or-refutation`: either a valid table exists, or every branch carries
--    a Farkas multiplier certificate (`Arithmetic.FarkasMultipliers`), and then
--    no valid table exists.
--
-- Proof idea.  A rule with F(a) = 0 imposes nothing.  Otherwise one nonzero
-- right-hand term (b,y) attains the maximum, and the rule becomes the linear
-- row z_a − z_b ≤ x − y.  Fixing the zero pattern and one witness per rule
-- gives a finite union of rational polyhedra.
--
-- Source.  Quantitative rule (17), the report on finite models of the
-- asymptotic-spectrum problems, §8.1; Schrijver, Theory of Linear and Integer
-- Programming, Cor. 7.1e for the Farkas dichotomy.  The relation producing a
-- rule is an input.  No tensor competitor is built, G3 and G4 stay open, and
-- the weighted-minor model does not resolve unrestricted Gaussian frames.
module Arithmetic.TableReduction where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just; fromMaybe)
open import Data.Fin.Base as Fin using (Fin)
open import Data.List.Base as L using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂; uncurry)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; zipWith)
import Data.Vec.Properties as V
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_; _+_; _*_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)
open import Arithmetic.FarkasComplete using (Row; row; Sat; dot; 0ᵛ; dot-0; _+ᵛ_; scaleᵛ; dot-+; dot-scale)
import Arithmetic.FarkasMultipliers as FM

------------------------------------------------------------------------
-- Linear rows over the log values

unitV : ∀ {n} → Fin n → Vec ℚ n
unitV Fin.zero = 1ℚ ∷ 0ᵛ
unitV (Fin.suc i) = 0ℚ ∷ unitV i

private
  one-id : ∀ t d → 1ℚ * t + d ≡ t + d
  one-id = solve-∀
  zero-id : ∀ t d → 0ℚ * t + d ≡ d
  zero-id = solve-∀
  plus0 : ∀ t → t + 0ℚ ≡ t
  plus0 = solve-∀

dot-unit : ∀ {n} (i : Fin n) z → dot (unitV i) z ≡ lookup z i
dot-unit Fin.zero (t ∷ z) = trans (cong (1ℚ * t +_) (dot-0 z)) (trans (one-id t 0ℚ) (plus0 t))
dot-unit (Fin.suc i) (t ∷ z) = trans (zero-id t (dot (unitV i) z)) (dot-unit i z)

-- the contradictory row 0 ≤ −1
bad : ∀ {n} → Row n
bad = row 0ᵛ (- 1ℚ)

bad-unsat : ∀ {n} (z : Vec ℚ n) → Sat z bad → ⊥
bad-unsat z s = Q.≤⇒≯ (subst (_≤ - 1ℚ) (dot-0 z) s) neg1<0
  where neg1<0 : - 1ℚ < 0ℚ
        neg1<0 = Q.negative⁻¹ _

-- z_a − z_b ≤ c
diffRow : ∀ {n} → Fin n → Fin n → ℚ → Row n
diffRow a b c = row (unitV a +ᵛ scaleᵛ (- 1ℚ) (unitV b)) c

dot-diff : ∀ {n} (a b : Fin n) (z : Vec ℚ n) →
  dot (unitV a +ᵛ scaleᵛ (- 1ℚ) (unitV b)) z ≡ lookup z a + (- 1ℚ) * lookup z b
dot-diff a b z = trans (dot-+ (unitV a) (scaleᵛ (- 1ℚ) (unitV b)) z)
  (cong₂ _+_ (dot-unit a z) (trans (dot-scale (- 1ℚ) (unitV b) z) (cong ((- 1ℚ) *_) (dot-unit b z))))

diff-sat : ∀ {n} (a b : Fin n) c (z : Vec ℚ n) → Sat z (diffRow a b c) → lookup z a + (- 1ℚ) * lookup z b ≤ c
diff-sat a b c z s = subst (_≤ c) (dot-diff a b z) s

diff-sat′ : ∀ {n} (a b : Fin n) c (z : Vec ℚ n) → lookup z a + (- 1ℚ) * lookup z b ≤ c → Sat z (diffRow a b c)
diff-sat′ a b c z s = subst (_≤ c) (sym (dot-diff a b z)) s

-- dot v z = q as two rows
eqRows : ∀ {n} → Vec ℚ n → ℚ → List (Row n)
eqRows v q = row v q ∷ row (scaleᵛ (- 1ℚ) v) (- q) ∷ []

private
  negneg : ∀ d → - ((- 1ℚ) * d) ≡ d
  negneg = solve-∀
  nn : ∀ q → - (- q) ≡ q
  nn = solve-∀
  negq : ∀ q → (- 1ℚ) * q ≡ - q
  negq = solve-∀

eq-sat : ∀ {n} (v : Vec ℚ n) q z → All (Sat z) (eqRows v q) → dot v z ≡ q
eq-sat v q z (s₁ ∷ s₂ ∷ []) = Q.≤-antisym s₁ ge
  where
    s₂′ : (- 1ℚ) * dot v z ≤ - q
    s₂′ = subst (_≤ - q) (dot-scale (- 1ℚ) v z) s₂
    ge : q ≤ dot v z
    ge = subst₂′ (Q.neg-antimono-≤ s₂′)
      where subst₂′ : - (- q) ≤ - ((- 1ℚ) * dot v z) → q ≤ dot v z
            subst₂′ h = subst (_≤ _) (nn q) (subst (_ ≤_) (negneg (dot v z)) h)

eq-sat′ : ∀ {n} (v : Vec ℚ n) q z → dot v z ≡ q → All (Sat z) (eqRows v q)
eq-sat′ v q z h = Q.≤-reflexive h ∷ subst (_≤ - q) (sym (dot-scale (- 1ℚ) v z))
                    (Q.≤-reflexive (trans (cong ((- 1ℚ) *_) h) (negq q))) ∷ []

------------------------------------------------------------------------
-- Finite enumeration of supports and witness indices

prodL : ∀ {A B : Set} → List A → List B → List (A × B)
prodL [] bs = []
prodL (a ∷ as) bs = map (a ,_) bs ++ prodL as bs

∈-prodL : ∀ {A B : Set} {a : A} {b : B} {as bs} → a ∈ as → b ∈ bs → (a , b) ∈ prodL as bs
∈-prodL {as = a ∷ as} (here refl) mb = ∈-++⁺ˡ (∈-map⁺ _ mb)
∈-prodL {as = a ∷ as} (there ma) mb = ∈-++⁺ʳ _ (∈-prodL ma mb)

rng : ℕ → List ℕ
rng zero = []
rng (suc k) = k ∷ rng k

∈-rng : ∀ {w k} → w ℕ.< k → w ∈ rng k
∈-rng {w} {suc k} h with ℕP.m<1+n⇒m<n∨m≡n h
... | inj₁ lt = there (∈-rng lt)
... | inj₂ refl = here refl

allBools : ∀ n → List (Vec Bool n)
allBools zero = [] ∷ []
allBools (suc n) = map (uncurry _∷_) (prodL (true ∷ false ∷ []) (allBools n))

∈-allBools : ∀ {n} (σ : Vec Bool n) → σ ∈ allBools n
∈-allBools [] = here refl
∈-allBools {suc n} (s ∷ σ) =
  ∈-map⁺ (uncurry _∷_) {x = s , σ} (∈-prodL {as = true ∷ false ∷ []} {bs = allBools n} (bool∈ s) (∈-allBools σ))
  where bool∈ : ∀ s → s ∈ (true ∷ false ∷ [])
        bool∈ true = here refl
        bool∈ false = there (here refl)

------------------------------------------------------------------------
-- Tables and specifications

-- F(a) e^{-x} ≤ max_{(b,y) ∈ B} F(b) e^{-y}
record Rule (n : ℕ) : Set where
  constructor rule
  field
    a : Fin n
    x : ℚ
    B : List (Fin n × ℚ)

mk : Bool → ℚ → Maybe ℚ
mk true q = just q
mk false q = nothing

mul : Maybe ℚ → Maybe ℚ → Maybe ℚ
mul (just p) (just q) = just (p + q)
mul _ _ = nothing

table : ∀ {n} → Vec Bool n → Vec ℚ n → Vec (Maybe ℚ) n
table = zipWith mk

lookup-table : ∀ {n} (σ : Vec Bool n) (z : Vec ℚ n) i → lookup (table σ z) i ≡ mk (lookup σ i) (lookup z i)
lookup-table σ z i = V.lookup-zipWith mk i σ z

RuleOk : ∀ {n} → Vec (Maybe ℚ) n → Rule n → Set
RuleOk T (rule a x B) = ∀ za → lookup T a ≡ just za →
  ∃ λ by → by ∈ B × ∃ λ zb → lookup T (proj₁ by) ≡ just zb ×
    za + (- 1ℚ) * zb ≤ x + (- 1ℚ) * proj₂ by

module Spec {n : ℕ} (u : Fin n) (prods : List (Fin n × Fin n × Fin n))
            (wires : List (Fin n × ℚ)) (rules : List (Rule n)) where

  Valid : Vec (Maybe ℚ) n → Set
  Valid T = lookup T u ≡ just 0ℚ
    × All (λ { (a , b , c) → lookup T c ≡ mul (lookup T a) (lookup T b) }) prods
    × All (λ { (c , ℓ) → lookup T c ≡ just ℓ }) wires
    × All (RuleOk T) rules

  private
    c-eq : ∀ c s → c + (- 1ℚ) * s ≡ 0ℚ → c ≡ s
    c-eq c s h = trans (back c s) (trans (cong (_+ s) h) (zl s))
      where back : ∀ c s → c ≡ (c + (- 1ℚ) * s) + s
            back = solve-∀
            zl : ∀ s → 0ℚ + s ≡ s
            zl = solve-∀
    c-eq′ : ∀ c s → c ≡ s → c + (- 1ℚ) * s ≡ 0ℚ
    c-eq′ c s h = trans (cong (λ t → t + (- 1ℚ) * s) h) (self s)
      where self : ∀ s → s + (- 1ℚ) * s ≡ 0ℚ
            self = solve-∀

  ----------------------------------------------------------------------
  -- Rows of a branch

  unitRows : Bool → List (Row n)
  unitRows true = eqRows (unitV u) 0ℚ
  unitRows false = bad ∷ []

  unit-sound : ∀ s (z : Vec ℚ n) → All (Sat z) (unitRows s) → mk s (lookup z u) ≡ just 0ℚ
  unit-sound true z h = cong just (trans (sym (dot-unit u z)) (eq-sat _ _ z h))
  unit-sound false z (h ∷ _) with bad-unsat z h
  ... | ()

  wireRows : Bool → Fin n → ℚ → List (Row n)
  wireRows true c ℓ = eqRows (unitV c) ℓ
  wireRows false c ℓ = bad ∷ []

  wire-sound : ∀ s c ℓ (z : Vec ℚ n) → All (Sat z) (wireRows s c ℓ) → mk s (lookup z c) ≡ just ℓ
  wire-sound true c ℓ z h = cong just (trans (sym (dot-unit c z)) (eq-sat _ _ z h))
  wire-sound false c ℓ z (h ∷ _) with bad-unsat z h
  ... | ()

  prodVec : Fin n → Fin n → Fin n → Vec ℚ n
  prodVec a b c = unitV c +ᵛ scaleᵛ (- 1ℚ) (unitV a +ᵛ unitV b)

  dot-prod : ∀ a b c (z : Vec ℚ n) →
    dot (prodVec a b c) z ≡ lookup z c + (- 1ℚ) * (lookup z a + lookup z b)
  dot-prod a b c z = trans (dot-+ (unitV c) (scaleᵛ (- 1ℚ) (unitV a +ᵛ unitV b)) z)
    (cong₂ _+_ (dot-unit c z)
      (trans (dot-scale (- 1ℚ) (unitV a +ᵛ unitV b) z)
        (cong ((- 1ℚ) *_) (trans (dot-+ (unitV a) (unitV b) z) (cong₂ _+_ (dot-unit a z) (dot-unit b z))))))

  prodRows : Bool → Bool → Bool → Fin n → Fin n → Fin n → List (Row n)
  prodRows true true true a b c = eqRows (prodVec a b c) 0ℚ
  prodRows false _ false a b c = []
  prodRows true false false a b c = []
  prodRows _ _ _ a b c = bad ∷ []

  prod-sound : ∀ sa sb sc a b c (z : Vec ℚ n) → All (Sat z) (prodRows sa sb sc a b c) →
    mk sc (lookup z c) ≡ mul (mk sa (lookup z a)) (mk sb (lookup z b))
  prod-sound true true true a b c z h =
    cong just (c-eq _ _ (trans (sym (dot-prod a b c z)) (eq-sat _ _ z h)))
  prod-sound true true false a b c z (h ∷ _) with bad-unsat z h
  ... | ()
  prod-sound true false true a b c z (h ∷ _) with bad-unsat z h
  ... | ()
  prod-sound true false false a b c z h = refl
  prod-sound false sb true a b c z (h ∷ _) with bad-unsat z h
  ... | ()
  prod-sound false true false a b c z h = refl
  prod-sound false false false a b c z h = refl

  -- i-th member of a list, counting from 1; 0 means "no witness"
  wit : ∀ {A : Set} → List A → ℕ → Maybe A
  wit xs zero = nothing
  wit [] (suc _) = nothing
  wit (x ∷ xs) (suc zero) = just x
  wit (x ∷ xs) (suc (suc k)) = wit xs (suc k)

  wit-∈ : ∀ {A : Set} (xs : List A) w p → wit xs w ≡ just p → p ∈ xs
  wit-∈ [] zero p ()
  wit-∈ [] (suc w) p ()
  wit-∈ (x ∷ xs) zero p ()
  wit-∈ (x ∷ xs) (suc zero) p refl = here refl
  wit-∈ (x ∷ xs) (suc (suc w)) p h = there (wit-∈ xs (suc w) p h)

  witB : Bool → Fin n → Fin n → ℚ → List (Row n)
  witB true a b c = diffRow a b c ∷ []
  witB false a b c = bad ∷ []

  ruleB : Vec Bool n → Bool → Fin n → ℚ → Maybe (Fin n × ℚ) → List (Row n)
  ruleB σ false a x _ = []
  ruleB σ true a x nothing = bad ∷ []
  ruleB σ true a x (just (b , y)) = witB (lookup σ b) a b (x + (- 1ℚ) * y)

  ruleRows : Vec Bool n → Rule n → ℕ → List (Row n)
  ruleRows σ (rule a x B) w = ruleB σ (lookup σ a) a x (wit B w)

  witB-sound : ∀ sb (σ : Vec Bool n) (z : Vec ℚ n) a b y x B → (b , y) ∈ B →
    lookup σ b ≡ sb → All (Sat z) (witB sb a b (x + (- 1ℚ) * y)) →
    ∃ λ by → by ∈ B × ∃ λ zb → lookup (table σ z) (proj₁ by) ≡ just zb ×
      lookup z a + (- 1ℚ) * zb ≤ x + (- 1ℚ) * proj₂ by
  witB-sound true σ z a b y x B m eqb (h ∷ _) =
    (b , y) , m , lookup z b , trans (lookup-table σ z b) (cong (λ s → mk s (lookup z b)) eqb) ,
    diff-sat a b _ z h
  witB-sound false σ z a b y x B m eqb (h ∷ _) with bad-unsat z h
  ... | ()

  ruleB-sound : ∀ sa (σ : Vec Bool n) (z : Vec ℚ n) a x B mw →
    (∀ p → mw ≡ just p → p ∈ B) → lookup σ a ≡ sa → All (Sat z) (ruleB σ sa a x mw) →
    RuleOk (table σ z) (rule a x B)
  ruleB-sound false σ z a x B mw hB eqa h za ha =
    case-absurd (trans (sym ha) (trans (lookup-table σ z a) (cong (λ s → mk s (lookup z a)) eqa)))
    where case-absurd : just za ≡ nothing → _
          case-absurd ()
  ruleB-sound true σ z a x B nothing hB eqa (h ∷ _) za ha with bad-unsat z h
  ... | ()
  ruleB-sound true σ z a x B (just (b , y)) hB eqa h za ha =
    subst (λ t → ∃ λ by → by ∈ B × ∃ λ zb → lookup (table σ z) (proj₁ by) ≡ just zb ×
                 t + (- 1ℚ) * zb ≤ x + (- 1ℚ) * proj₂ by)
          (just-inj (trans (sym (trans (lookup-table σ z a) (cong (λ s → mk s (lookup z a)) eqa))) ha))
          (witB-sound (lookup σ b) σ z a b y x B (hB (b , y) refl) refl h)
    where just-inj : ∀ {p q : ℚ} → just p ≡ just q → p ≡ q
          just-inj refl = refl

  rule-sound : ∀ (σ : Vec Bool n) (z : Vec ℚ n) r w → All (Sat z) (ruleRows σ r w) → RuleOk (table σ z) r
  rule-sound σ z (rule a x B) w h =
    ruleB-sound (lookup σ a) σ z a x B (wit B w) (λ p e → wit-∈ B w p e) refl h

  ruRows : Vec Bool n → List (Rule n) → List ℕ → List (Row n)
  ruRows σ [] _ = []
  ruRows σ (r ∷ rs) [] = bad ∷ []
  ruRows σ (r ∷ rs) (w ∷ ws) = ruleRows σ r w ++ ruRows σ rs ws

  prRows : Vec Bool n → List (Fin n × Fin n × Fin n) → List (Row n)
  prRows σ [] = []
  prRows σ ((a , b , c) ∷ ps) = prodRows (lookup σ a) (lookup σ b) (lookup σ c) a b c ++ prRows σ ps

  wiRows : Vec Bool n → List (Fin n × ℚ) → List (Row n)
  wiRows σ [] = []
  wiRows σ ((c , ℓ) ∷ ws) = wireRows (lookup σ c) c ℓ ++ wiRows σ ws

  system : Vec Bool n → List ℕ → List (Row n)
  system σ ws = unitRows (lookup σ u) ++ (prRows σ prods ++ (wiRows σ wires ++ ruRows σ rules ws))

  prs-sound : ∀ σ (z : Vec ℚ n) ps → All (Sat z) (prRows σ ps) →
    All (λ { (a , b , c) → lookup (table σ z) c ≡ mul (lookup (table σ z) a) (lookup (table σ z) b) }) ps
  prs-sound σ z [] h = []
  prs-sound σ z ((a , b , c) ∷ ps) h with ++⁻ (prodRows (lookup σ a) (lookup σ b) (lookup σ c) a b c) h
  ... | h₁ , h₂ =
    trans (lookup-table σ z c)
      (trans (prod-sound _ _ _ a b c z h₁)
        (sym (cong₂ mul (lookup-table σ z a) (lookup-table σ z b)))) ∷ prs-sound σ z ps h₂

  wis-sound : ∀ σ (z : Vec ℚ n) ws → All (Sat z) (wiRows σ ws) →
    All (λ { (c , ℓ) → lookup (table σ z) c ≡ just ℓ }) ws
  wis-sound σ z [] h = []
  wis-sound σ z ((c , ℓ) ∷ ws) h with ++⁻ (wireRows (lookup σ c) c ℓ) h
  ... | h₁ , h₂ = trans (lookup-table σ z c) (wire-sound _ c ℓ z h₁) ∷ wis-sound σ z ws h₂

  rus-sound : ∀ σ (z : Vec ℚ n) rs ws → All (Sat z) (ruRows σ rs ws) → All (RuleOk (table σ z)) rs
  rus-sound σ z [] ws h = []
  rus-sound σ z (r ∷ rs) [] (h ∷ _) with bad-unsat z h
  ... | ()
  rus-sound σ z (r ∷ rs) (w ∷ ws) h with ++⁻ (ruleRows σ r w) h
  ... | h₁ , h₂ = rule-sound σ z r w h₁ ∷ rus-sound σ z rs ws h₂

  -- A solution of the branch system is a valid table.
  soundness : ∀ σ ws (z : Vec ℚ n) → All (Sat z) (system σ ws) → Valid (table σ z)
  soundness σ ws z h with ++⁻ (unitRows (lookup σ u)) h
  ... | h₁ , h₂ with ++⁻ (prRows σ prods) h₂
  ... | h₃ , h₄ with ++⁻ (wiRows σ wires) h₄
  ... | h₅ , h₆ =
    trans (lookup-table σ z u) (unit-sound _ z h₁) , prs-sound σ z prods h₃ ,
    wis-sound σ z wires h₅ , rus-sound σ z rules ws h₆

  -- witness indices: one per rule, within the range of its premise list
  gen : List (Rule n) → List (List ℕ)
  gen [] = [] ∷ []
  gen (rule a x B ∷ rs) = map (uncurry _∷_) (prodL (rng (suc (L.length B))) (gen rs))

  ∈-gen-cons : ∀ {a x B rs w ws} → w ℕ.< suc (L.length B) → ws ∈ gen rs → (w ∷ ws) ∈ gen (rule a x B ∷ rs)
  ∈-gen-cons lt m = ∈-map⁺ (uncurry _∷_) (∈-prodL (∈-rng lt) m)

  branches : List (Vec Bool n × List ℕ)
  branches = prodL (allBools n) (gen rules)

  ----------------------------------------------------------------------
  -- Completeness: a valid table lies in a branch

  module Complete (T : Vec (Maybe ℚ) n) where

    σ : Vec Bool n
    σ = V.map is-just T

    z : Vec ℚ n
    z = V.map (fromMaybe 0ℚ) T

    σ-just : ∀ i {q} → lookup T i ≡ just q → lookup σ i ≡ true
    σ-just i h = trans (V.lookup-map i is-just T) (cong is-just h)

    σ-nothing : ∀ i → lookup T i ≡ nothing → lookup σ i ≡ false
    σ-nothing i h = trans (V.lookup-map i is-just T) (cong is-just h)

    z-just : ∀ i {q} → lookup T i ≡ just q → lookup z i ≡ q
    z-just i h = trans (V.lookup-map i (fromMaybe 0ℚ) T) (cong (fromMaybe 0ℚ) h)

    unit-complete : lookup T u ≡ just 0ℚ → All (Sat z) (unitRows (lookup σ u))
    unit-complete h = subst (λ s → All (Sat z) (unitRows s)) (sym (σ-just u h))
      (eq-sat′ _ _ z (trans (dot-unit u z) (z-just u h)))

    wire-complete : ∀ c ℓ → lookup T c ≡ just ℓ → All (Sat z) (wireRows (lookup σ c) c ℓ)
    wire-complete c ℓ h = subst (λ s → All (Sat z) (wireRows s c ℓ)) (sym (σ-just c h))
      (eq-sat′ _ _ z (trans (dot-unit c z) (z-just c h)))

    prod-complete : ∀ a b c (ta tb : Maybe ℚ) → lookup T a ≡ ta → lookup T b ≡ tb →
      lookup T c ≡ mul ta tb → All (Sat z) (prodRows (lookup σ a) (lookup σ b) (lookup σ c) a b c)
    prod-complete a b c (just pa) (just pb) ea eb ec =
      subst₃′ (eq-sat′ _ _ z (trans (dot-prod a b c z) (c-eq′ _ _ (trans (z-just c ec) (cong₂ _+_ (sym (z-just a ea)) (sym (z-just b eb)))))))
      where
        subst₃′ : All (Sat z) (eqRows (prodVec a b c) 0ℚ) → _
        subst₃′ r = subst (λ s → All (Sat z) (prodRows (lookup σ a) (lookup σ b) s a b c)) (sym (σ-just c ec))
                      (subst (λ s → All (Sat z) (prodRows (lookup σ a) s true a b c)) (sym (σ-just b eb))
                        (subst (λ s → All (Sat z) (prodRows s true true a b c)) (sym (σ-just a ea)) r))
    prod-complete a b c (just pa) nothing ea eb ec =
      subst (λ s → All (Sat z) (prodRows (lookup σ a) (lookup σ b) s a b c)) (sym (σ-nothing c ec))
        (subst (λ s → All (Sat z) (prodRows (lookup σ a) s false a b c)) (sym (σ-nothing b eb))
          (subst (λ s → All (Sat z) (prodRows s false false a b c)) (sym (σ-just a ea)) []))
    prod-complete a b c nothing tb ea eb ec =
      subst (λ s → All (Sat z) (prodRows (lookup σ a) (lookup σ b) s a b c)) (sym (σ-nothing c ec))
        (subst (λ s → All (Sat z) (prodRows s (lookup σ b) false a b c)) (sym (σ-nothing a ea)) (pr₀ (lookup σ b)))
      where pr₀ : ∀ s → All (Sat z) (prodRows false s false a b c)
            pr₀ true = []
            pr₀ false = []

    -- a witness index inside the premise list
    wit-index : ∀ {A : Set} {B : List A} {p} → p ∈ B → ∃ λ w → wit B w ≡ just p × w ℕ.< suc (L.length B)
    wit-index (here refl) = 1 , refl , ℕ.s≤s (ℕ.s≤s ℕ.z≤n)
    wit-index {B = x ∷ B} (there m) with wit-index m
    ... | suc w , e , lt = suc (suc w) , e , ℕ.s≤s lt
    ... | zero , () , _

    rule-complete : ∀ r → RuleOk T r → ∃ λ w → w ℕ.< suc (L.length (Rule.B r)) × All (Sat z) (ruleRows σ r w)
    rule-complete (rule a x B) ok with lookup T a in ea
    ... | nothing = 0 , ℕ.s≤s ℕ.z≤n , subst (λ s → All (Sat z) (ruleB σ s a x (wit B 0))) (sym (σ-nothing a ea)) []
    ... | just za with ok za refl
    ... | (b , y) , m , zb , eb , le with wit-index m
    ... | w , ew , lt = w , lt ,
          subst (λ s → All (Sat z) (ruleB σ s a x (wit B w))) (sym (σ-just a ea))
            (subst (λ t → All (Sat z) (ruleB σ true a x t)) (sym ew)
              (subst (λ s → All (Sat z) (witB s a b (x + (- 1ℚ) * y))) (sym (σ-just b eb))
                (diff-sat′ a b _ z (subst₂ (λ s t → s + (- 1ℚ) * t ≤ x + (- 1ℚ) * y) (sym (z-just a ea)) (sym (z-just b eb)) le) ∷ [])))

    prs-complete : ∀ ps → All (λ { (a , b , c) → lookup T c ≡ mul (lookup T a) (lookup T b) }) ps →
      All (Sat z) (prRows σ ps)
    prs-complete [] [] = []
    prs-complete ((a , b , c) ∷ ps) (h ∷ hs) =
      ++⁺ (prod-complete a b c _ _ refl refl h) (prs-complete ps hs)

    wis-complete : ∀ ws → All (λ { (c , ℓ) → lookup T c ≡ just ℓ }) ws → All (Sat z) (wiRows σ ws)
    wis-complete [] [] = []
    wis-complete ((c , ℓ) ∷ ws) (h ∷ hs) = ++⁺ (wire-complete c ℓ h) (wis-complete ws hs)

    rus-complete : ∀ rs → All (RuleOk T) rs → ∃ λ ws → ws ∈ gen rs × All (Sat z) (ruRows σ rs ws)
    rus-complete [] [] = [] , here refl , []
    rus-complete (r@(rule a x B) ∷ rs) (h ∷ hs) with rule-complete r h | rus-complete rs hs
    ... | w , lt , sat | ws , m , sats = w ∷ ws , ∈-gen-cons {a} {x} {B} {rs} lt m , ++⁺ sat sats

  -- Every valid table is a solution of the system of some listed branch.
  completeness : ∀ T → Valid T →
    ∃ λ σ → ∃ λ ws → ∃ λ (z : Vec ℚ n) → (σ , ws) ∈ branches × All (Sat z) (system σ ws)
  completeness T (hu , hp , hw , hr) with Complete.rus-complete T rules hr
  ... | ws , m , sats =
    Complete.σ T , ws , Complete.z T , ∈-prodL (∈-allBools (Complete.σ T)) m ,
    ++⁺ (Complete.unit-complete T hu)
      (++⁺ (Complete.prs-complete T prods hp) (++⁺ (Complete.wis-complete T wires hw) sats))

  ----------------------------------------------------------------------
  -- The dichotomy

  search : ∀ {A : Set} {P Q : A → Set} (bs : List A) → (∀ b → P b ⊎ Q b) →
    (∃ λ b → b ∈ bs × P b) ⊎ All Q bs
  search [] d = inj₂ []
  search (b ∷ bs) d with d b
  ... | inj₁ p = inj₁ (b , here refl , p)
  ... | inj₂ q with search bs d
  ... | inj₁ (b′ , m , p) = inj₁ (b′ , there m , p)
  ... | inj₂ qs = inj₂ (q ∷ qs)

  -- Either some valid table exists, or every branch is refuted by multipliers
  -- and no valid table exists.
  table-or-refutation :
    (∃ λ T → Valid T) ⊎
    (All (λ { (σ , ws) → FM.Certificate (system σ ws) }) branches × (∀ T → Valid T → ⊥))
  table-or-refutation with search {P = λ { (σ , ws) → ∃ λ z → All (Sat z) (system σ ws) }}
                                  {Q = λ { (σ , ws) → FM.Certificate (system σ ws) }}
                                  branches (λ { (σ , ws) → FM.farkas-multipliers (system σ ws) })
  ... | inj₁ ((σ , ws) , _ , z , sat) = inj₁ (table σ z , soundness σ ws z sat)
  ... | inj₂ certs = inj₂ (certs , λ T v → refute T v certs)
    where
      refute : ∀ T → Valid T → All (λ { (σ , ws) → FM.Certificate (system σ ws) }) branches → ⊥
      refute T v certs with completeness T v
      ... | σ , ws , z , m , sat = FM.certificate-excludes-solution (system σ ws) (lookup-cert m certs) z sat
        where
          lookup-cert : ∀ {A : Set} {Q : A → Set} {a bs} → a ∈ bs → All Q bs → Q a
          lookup-cert (here refl) (q ∷ _) = q
          lookup-cert (there m) (_ ∷ qs) = lookup-cert m qs
