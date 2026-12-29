{-# OPTIONS --safe --without-K #-}
-- Averaging finitely many responses to block queries (formula (16) of the source).
--
-- Setting.  There are m tests.  Scaled integers: a response is a vector U ∈ ℤ^m of
-- scaled deficits u_j (true value U_j / D with D = d+1 ≥ 1).  An oracle `resp` takes
-- a vector k ∈ ℕ^m of multiplicities and returns U = resp k with
--     Σ_j k_j U_j ≤ C₀,   U_j ≤ B,   U_j² ≤ E                       (contract)
-- (formula (15); with |U_j| ≤ B take E = B²).
--
-- Algorithm.  Q₀ = 0.  Round t: k_j = ⌊K Q_j / D⌋ (integer part), U = resp k,
-- Q_j ← max(0, Q_j + U_j).
--
-- Results.
--  * `pos-sq`           (max(0,x))² ≤ x²: the positive part does not increase a square.
--  * `floor-split`      K Q = r + k D with 0 ≤ r < D (the rational floor error).
--  * `step-sq`          K Σ Q′_j² ≤ K Σ Q_j² + 2 D Σ k_j U_j + m (2 D B + K E).
--  * `run`              K Σ_j Q_j² ≤ T (2 D C₀ + m (2 D B + K E)) after T rounds (with the cumulative deficits dominated by Q).
--  * `mean-deficit-bound` for each test j, with S_j = Σ_t U_j(t) the cumulative
--    deficit, K · max(0,S_j)² ≤ T (2 D C₀ + m (2 D B + K E)).  This is (16) in
--    squared form: the mean deficit S_j/(T D) has positive part at most
--    sqrt( (2 D C₀ + m (2 D B + K E)) / (K T) ) / D.
--
-- Proof idea.  Q_j ≥ cumulative deficit S_j; the squared norm of Q grows by at most a
-- constant per round, because Q·U is controlled by the oracle contract up to the
-- floor error (each remainder < D contributes at most D·B).
--
-- Source.  §7.2 of the G3/G4 finite models report.  The oracle contract is an
-- input: this module does not construct admissible responses, rank families or
-- tensor competitors, and does not resolve G3 or G4.
module Arithmetic.ResponseAveraging where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n; m%n<n)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _*_; _-_; _≤_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; replicate; map)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; []; _∷_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

------------------------------------------------------------------------
-- Positive part

pos : ℤ → ℕ
pos (+ n) = n
pos -[1+ n ] = 0

pos-ge : ∀ x → x ≤ + pos x
pos-ge (+ n) = ℤ.≤-refl
pos-ge -[1+ n ] = ℤ.-≤+

pos-sq : ∀ x → + pos x * + pos x ≤ x * x
pos-sq (+ n) = ℤ.≤-refl
pos-sq -[1+ n ] = ℤ.+≤+ ℕ.z≤n

pos-mono : ∀ {x q} → x ≤ + q → pos x ℕ.≤ q
pos-mono {+ n} (ℤ.+≤+ h) = h
pos-mono { -[1+ n ]} _ = ℕ.z≤n

------------------------------------------------------------------------
-- One coordinate

private
  expand : ∀ K Q U r k D → K * Q ≡ r + k * D →
    K * ((Q + U) * (Q + U)) ≡ K * (Q * Q) + (+ 2 * (r * U) + + 2 * (D * (k * U))) + K * (U * U)
  expand K Q U r k D e =
    trans (aux1 K Q U) (trans (cong (λ z → K * (Q * Q) + + 2 * (z * U) + K * (U * U)) e) (aux2 K Q U r k D))
    where
      aux1 : ∀ K Q U → K * ((Q + U) * (Q + U)) ≡ K * (Q * Q) + + 2 * ((K * Q) * U) + K * (U * U)
      aux1 = solve-∀
      aux2 : ∀ K Q U r k D → K * (Q * Q) + + 2 * ((r + k * D) * U) + K * (U * U)
             ≡ K * (Q * Q) + (+ 2 * (r * U) + + 2 * (D * (k * U))) + K * (U * U)
      aux2 = solve-∀

-- K Q = r + k D with r = KQ mod D, k = ⌊KQ / D⌋
floor-split : ∀ K Q d → + K * + Q ≡ + (K ℕ.* Q % suc d) + + (K ℕ.* Q / suc d) * + suc d
floor-split K Q d =
  trans (sym (ℤ.pos-* K Q))
    (trans (cong +_ (m≡m%n+[m/n]*n (K ℕ.* Q) (suc d)))
           (trans (ℤ.pos-+ (K ℕ.* Q % suc d) (K ℕ.* Q / suc d ℕ.* suc d))
                  (cong (λ z → + (K ℕ.* Q % suc d) + z) (ℤ.pos-* (K ℕ.* Q / suc d) (suc d)))))

-- r U ≤ D B for 0 ≤ r ≤ D and U ≤ B
rU-bound : ∀ r D B U → r ℕ.≤ D → U ≤ + B → + r * U ≤ + D * + B
rU-bound r D B U rD hU =
  ℤ.≤-trans (ℤ.*-monoˡ-≤-nonNeg (+ r) hU)
    (ℤ.*-monoʳ-≤-nonNeg (+ B) (ℤ.+≤+ rD))

-- coordinate inequality:  K·pos(Q+U)² ≤ K Q² + 2 D k U + 2 D B + K E
coord : ∀ K d Q U B E → U ≤ + B → U * U ≤ + E →
  + K * + (pos (+ Q + U) ℕ.* pos (+ Q + U))
    ≤ + K * + (Q ℕ.* Q) + + 2 * (+ suc d * (+ (K ℕ.* Q / suc d) * U)) + (+ 2 * (+ suc d * + B) + + K * + E)
coord K d Q U B E hU hU2 =
  ℤ.≤-trans (ℤ.≤-reflexive (cong (λ z → + K * z) (ℤ.pos-* (pos x) (pos x))))
  (ℤ.≤-trans (ℤ.*-monoˡ-≤-nonNeg (+ K) (pos-sq x))
  (ℤ.≤-trans (ℤ.≤-reflexive (expand (+ K) (+ Q) U r k (+ suc d) (floor-split K Q d)))
  (ℤ.≤-trans step (ℤ.≤-reflexive fin))))
  where
    x = + Q + U
    r = + (K ℕ.* Q % suc d)
    k = + (K ℕ.* Q / suc d)
    rb : r * U ≤ + suc d * + B
    rb = rU-bound (K ℕ.* Q % suc d) (suc d) B U (ℕ.<⇒≤ (m%n<n (K ℕ.* Q) (suc d))) hU
    ku : + K * (U * U) ≤ + K * + E
    ku = ℤ.*-monoˡ-≤-nonNeg (+ K) hU2
    step : + K * (+ Q * + Q) + (+ 2 * (r * U) + + 2 * (+ suc d * (k * U))) + + K * (U * U)
           ≤ + K * (+ Q * + Q) + (+ 2 * (+ suc d * + B) + + 2 * (+ suc d * (k * U))) + + K * + E
    step = ℤ.+-mono-≤ (ℤ.+-monoʳ-≤ (+ K * (+ Q * + Q)) (ℤ.+-monoˡ-≤ _ (ℤ.*-monoˡ-≤-nonNeg (+ 2) rb))) ku
    fin : + K * (+ Q * + Q) + (+ 2 * (+ suc d * + B) + + 2 * (+ suc d * (k * U))) + + K * + E
          ≡ + K * + (Q ℕ.* Q) + + 2 * (+ suc d * (k * U)) + (+ 2 * (+ suc d * + B) + + K * + E)
    fin = trans (cong (λ z → z + (+ 2 * (+ suc d * + B) + + 2 * (+ suc d * (k * U))) + + K * + E) (cong (λ z → + K * z) (sym (ℤ.pos-* Q Q))))
                (arr (+ K * + (Q ℕ.* Q)) (+ 2 * (+ suc d * + B)) (+ 2 * (+ suc d * (k * U))) (+ K * + E))
      where arr : ∀ a b c e → a + (b + c) + e ≡ a + c + (b + e)
            arr = solve-∀

------------------------------------------------------------------------
-- Vectors of tests

open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (zipWith)
import Data.Vec.Properties as V

-- Σ k_j U_j
dot : ∀ {m} → Vec ℕ m → Vec ℤ m → ℤ              -- Σ k_j U_j
dot [] [] = 0ℤ
dot (k ∷ ks) (u ∷ us) = + k * u + dot ks us

-- U_j ≤ B and U_j² ≤ E for every j
Bnd : ℕ → ℕ → ∀ {m} → Vec ℤ m → Set
Bnd B E [] = ⊤
Bnd B E (u ∷ us) = u ≤ + B × u * u ≤ + E × Bnd B E us

private
  ssum : ∀ {m} → Vec ℕ m → ℤ                     -- Σ Q_j²
  ssum [] = 0ℤ
  ssum (q ∷ Q) = + (q ℕ.* q) + ssum Q

  kvec : ℕ → ℕ → ∀ {m} → Vec ℕ m → Vec ℕ m         -- k_j = ⌊K Q_j / D⌋
  kvec K d = map (λ q → K ℕ.* q / suc d)

  upd : ∀ {m} → Vec ℕ m → Vec ℤ m → Vec ℕ m        -- Q_j ← max(0, Q_j + U_j)
  upd = zipWith (λ q u → pos (+ q + u))

  comb : ∀ x y a b t s c mc → x ≤ a + t + c → y ≤ b + s + mc → x + y ≤ (a + b) + (t + s) + (c + mc)
  comb x y a b t s c mc hx hy =
    ℤ.≤-trans (ℤ.+-mono-≤ hx hy) (ℤ.≤-reflexive (r a t c b s mc))
    where r : ∀ a t c b s mc → a + t + c + (b + s + mc) ≡ (a + b) + (t + s) + (c + mc)
          r = solve-∀

private
  nil : ∀ K D c → K * 0ℤ ≡ K * 0ℤ + + 2 * (D * 0ℤ) + 0ℤ * c
  nil = solve-∀

  distr : ∀ K p S → K * (p + S) ≡ K * p + K * S
  distr = solve-∀

  fin : ∀ K qq S D kq u dt c M →
    (K * qq + K * S) + (+ 2 * (D * (kq * u)) + + 2 * (D * dt)) + (c + M * c)
    ≡ K * (qq + S) + + 2 * (D * (kq * u + dt)) + (+ 1 + M) * c
  fin = solve-∀

-- step bound summed over all tests
step-sq : ∀ K d B E {m} (Q : Vec ℕ m) (U : Vec ℤ m) → Bnd B E U →
  + K * ssum (upd Q U) ≤ + K * ssum Q + + 2 * (+ suc d * dot (kvec K d Q) U) + + m * (+ 2 * (+ suc d * + B) + + K * + E)
step-sq K d B E [] [] _ = ℤ.≤-reflexive (nil (+ K) (+ suc d) (+ 2 * (+ suc d * + B) + + K * + E))
step-sq K d B E {suc m} (q ∷ Q) (u ∷ U) (hB , hE , hs) =
  ℤ.≤-trans (ℤ.≤-reflexive (distr (+ K) (+ (pos (+ q + u) ℕ.* pos (+ q + u))) (ssum (upd Q U))))
  (ℤ.≤-trans (comb (+ K * + (pos (+ q + u) ℕ.* pos (+ q + u))) (+ K * ssum (upd Q U))
                  (+ K * + (q ℕ.* q)) (+ K * ssum Q)
                  (+ 2 * (+ suc d * (+ (K ℕ.* q / suc d) * u))) (+ 2 * (+ suc d * dot (kvec K d Q) U))
                  (+ 2 * (+ suc d * + B) + + K * + E) (+ m * (+ 2 * (+ suc d * + B) + + K * + E))
                  (coord K d q u B E hB hE) (step-sq K d B E Q U hs))
             (ℤ.≤-reflexive (fin (+ K) (+ (q ℕ.* q)) (ssum Q) (+ suc d) (+ (K ℕ.* q / suc d)) u
                                 (dot (kvec K d Q) U) (+ 2 * (+ suc d * + B) + + K * + E) (+ m))))

private
  Dom : ∀ {m} → Vec ℤ m → Vec ℕ m → Set
  Dom [] [] = ⊤
  Dom (s ∷ S) (q ∷ Q) = s ≤ + q × Dom S Q

  Dom-upd : ∀ {m} (S : Vec ℤ m) (Q : Vec ℕ m) (U : Vec ℤ m) → Dom S Q → Dom (zipWith _+_ S U) (upd Q U)
  Dom-upd [] [] [] _ = tt
  Dom-upd (s ∷ S) (q ∷ Q) (u ∷ U) (h , hs) =
    ℤ.≤-trans (ℤ.+-monoˡ-≤ u h) (pos-ge (+ q + u)) , Dom-upd S Q U hs

  ssum-nonneg : ∀ {m} (Q : Vec ℕ m) → 0ℤ ≤ ssum Q
  ssum-nonneg [] = ℤ.≤-refl
  ssum-nonneg (q ∷ Q) = ℤ.+-mono-≤ (ℤ.+≤+ ℕ.z≤n) (ssum-nonneg Q)

  sq-le-ssum : ∀ {m} (Q : Vec ℕ m) (j : Fin m) → + (lookup Q j ℕ.* lookup Q j) ≤ ssum Q
  sq-le-ssum (q ∷ Q) zero = ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.+-identityʳ (+ (q ℕ.* q)))))
                                     (ℤ.+-monoʳ-≤ (+ (q ℕ.* q)) (ssum-nonneg Q))
  sq-le-ssum (q ∷ Q) (suc j) = ℤ.≤-trans (sq-le-ssum Q j)
    (ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.+-identityˡ (ssum Q)))) (ℤ.+-monoˡ-≤ (ssum Q) (ℤ.+≤+ {n = q ℕ.* q} ℕ.z≤n)))

  Dom-lookup : ∀ {m} (S : Vec ℤ m) (Q : Vec ℕ m) → Dom S Q → ∀ j → lookup S j ≤ + lookup Q j
  Dom-lookup (s ∷ S) (q ∷ Q) (h , _) zero = h
  Dom-lookup (s ∷ S) (q ∷ Q) (_ , hs) (suc j) = Dom-lookup S Q hs j

-- An oracle for fixed parameters: for every multiplicity vector k it returns
-- scaled deficits U with Σ k_j U_j ≤ C₀, U_j ≤ B and U_j² ≤ E.
record Oracle (m B E C₀ : ℕ) : Set where
  field
    resp : Vec ℕ m → Vec ℤ m
    bounded : ∀ k → Bnd B E (resp k)
    budget : ∀ k → dot k (resp k) ≤ + C₀

module _ {m B E C₀ : ℕ} (O : Oracle m B E C₀) (K d : ℕ) where
  open Oracle O

  -- per-round constant
  c₁ : ℤ
  c₁ = + 2 * (+ suc d * + C₀) + + m * (+ 2 * (+ suc d * + B) + + K * + E)

  -- after T rounds: K Σ Q_j² ≤ T c₁, and the cumulative deficits S_j are ≤ Q_j
  run : ∀ T → ∃ λ (Q : Vec ℕ m) → ∃ λ (S : Vec ℤ m) → (+ K * ssum Q ≤ + T * c₁) × Dom S Q
  run zero = replicate m 0 , replicate m 0ℤ , ℤ.≤-reflexive (z0 m) , dz m
    where
      z0' : ∀ m → ssum (replicate m 0) ≡ 0ℤ
      z0' zero = refl
      z0' (suc m) = trans (ℤ.+-identityˡ _) (z0' m)
      z0 : ∀ m → + K * ssum (replicate m 0) ≡ + zero * c₁
      z0 m = trans (cong (λ z → + K * z) (z0' m)) (trans (ℤ.*-zeroʳ (+ K)) (sym (ℤ.*-zeroˡ c₁)))
      dz : ∀ m → Dom (replicate m 0ℤ) (replicate m 0)
      dz zero = tt
      dz (suc m) = ℤ.≤-refl , dz m
  run (suc T) with run T
  ... | Q , S , hQ , hS = upd Q U , zipWith _+_ S U , bound , Dom-upd S Q U hS
    where
      U = resp (kvec K d Q)
      bound : + K * ssum (upd Q U) ≤ + suc T * c₁
      bound = ℤ.≤-trans (step-sq K d B E Q U (bounded (kvec K d Q)))
        (ℤ.≤-trans (ℤ.+-mono-≤ (ℤ.+-mono-≤ hQ (ℤ.*-monoˡ-≤-nonNeg (+ 2) (ℤ.*-monoˡ-≤-nonNeg (+ suc d) (budget (kvec K d Q))))) ℤ.≤-refl)
                   (ℤ.≤-reflexive (assoc (+ T) (+ 2 * (+ suc d * + C₀)) (+ m * (+ 2 * (+ suc d * + B) + + K * + E)))))
        where assoc : ∀ T a b → T * (a + b) + a + b ≡ (+ 1 + T) * (a + b)
              assoc = solve-∀

  -- Squared form of (16): after T rounds, every test j has cumulative deficit S_j with
  -- K · (max(0, S_j))² ≤ T c₁.
  mean-deficit-bound : ∀ T → ∃ λ (S : Vec ℤ m) → ∀ j →
    + K * + (pos (lookup S j) ℕ.* pos (lookup S j)) ≤ + T * c₁
  mean-deficit-bound T with run T
  ... | Q , S , hQ , hS = S , λ j →
    ℤ.≤-trans (ℤ.*-monoˡ-≤-nonNeg (+ K)
                (ℤ.≤-trans (ℤ.+≤+ (ℕ.*-mono-≤ (pos-mono (Dom-lookup S Q hS j)) (pos-mono (Dom-lookup S Q hS j))))
                           (sq-le-ssum Q j)))
      hQ
