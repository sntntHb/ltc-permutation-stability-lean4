/-
  FORM-20210: Stability of Homomorphisms, Coverings and Cocycles II
  (M. Chapman & A. Lubotzky, arXiv:2311.06706, Problem 6.10)

  Standalone pure Lean 4 (v4.36.0, Init-only) formalization of:
    - Theorem A: Exact Orbit-Dual Syndrome Identity and Strict Degree-Preserving
      Stability Transfer for Locally Testable Codes with Permutation Coefficients
      (commuting-involution actions Hom(F_2^n, Sym(N)), single- and multi-orbit).
    - Theorem B1: Sharp Constant-Distance Instability (d_h >= 1/4 at defect 1/(2r))
      of the unconstrained presentation P_0 = <x_1,...,x_{2r} | x_i^2, [x_i,x_j]>
      via the extraspecial 2-groups E_r (even under flexible Sym(M), M >= 2^{2r+1}).
    - Theorem B2: Blocking of 2-Step Nilpotent Obstructions by Code Minimum
      Distance (eps_comm >= delta^2 for any non-abelian 2-step nilpotent lift).
-/

namespace Form20210

/-! ## Section 1: Finite Sums, Counts, and F_2 Vector Space Primitives -/

/-- Sum of `f i` for `i : Fin n`. -/
def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

/-- Count of `i : Fin n` with `P i = true`. -/
def finCount (n : Nat) (P : Fin n → Bool) : Nat :=
  finSum n (fun i => if P i then 1 else 0)

/-- XOR sum of `f i` for `i : Fin n`. -/
def finXor : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => Bool.xor (finXor n (fun i => f i.castSucc)) (f (Fin.last n))

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finCount_congr {n : Nat} {P Q : Fin n → Bool} (h : ∀ i, P i = Q i) :
    finCount n P = finCount n Q := by
  apply finSum_congr
  intro i
  rw [h i]

theorem finXor_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    finXor n f = finXor n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finXor]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_const (n c : Nat) : finSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.succ_mul]

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.add_mul]

theorem finSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_single {n : Nat} (k : Fin n) (c : Nat) :
    finSum n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k.val < n
    · have hlast : Fin.last n ≠ k := by
        intro heq
        have : n = k.val := congrArg Fin.val heq
        omega
      simp only [hlast, ↓reduceIte, Nat.add_zero]
      have hcast : ∀ i : Fin n, (if i.castSucc = k then c else 0) =
          (if i = ⟨k.val, hk⟩ then c else 0) := by
        intro i
        by_cases h : i.val = k.val
        · have h1 : i.castSucc = k := Fin.ext h
          have h2 : i = ⟨k.val, hk⟩ := Fin.ext h
          simp [h2]
        · have h1 : i.castSucc ≠ k := fun heq => h (congrArg Fin.val heq)
          have h2 : i ≠ ⟨k.val, hk⟩ := fun heq => h (congrArg Fin.val heq)
          simp [h1, h2]
      rw [finSum_congr hcast]
      exact ih ⟨k.val, hk⟩
    · have hkval : k = Fin.last n := by
        apply Fin.ext
        simp only [Fin.val_last]
        have := k.isLt
        omega
      simp only [hkval.symm, ↓reduceIte]
      have hzero : ∀ i : Fin n, (if i.castSucc = k then c else 0) = 0 := by
        intro i
        have hne : i.castSucc ≠ k := by
          intro heq
          have : i.val = k.val := congrArg Fin.val heq
          have := i.isLt
          have hkv : k.val = n := by rw [hkval]; rfl
          omega
        simp [hne]
      rw [finSum_congr hzero, finSum_zero, Nat.zero_add]

theorem finSum_split_at {n : Nat} (k : Fin n) (f : Fin n → Nat) :
    finSum n f = finSum n (fun i => if i = k then 0 else f i) + f k := by
  have h1 : ∀ i : Fin n, f i = (if i = k then 0 else f i) + (if i = k then f k else 0) := by
    intro i
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  calc finSum n f
      = finSum n (fun i => (if i = k then 0 else f i) + (if i = k then f k else 0)) :=
        finSum_congr h1
    _ = finSum n (fun i => if i = k then 0 else f i) +
        finSum n (fun i => if i = k then f k else 0) := finSum_add _ _
    _ = finSum n (fun i => if i = k then 0 else f i) + f k := by rw [finSum_single]

theorem finSum_le_of_mem {n : Nat} (k : Fin n) (f : Fin n → Nat) :
    f k ≤ finSum n f := by
  rw [finSum_split_at k f]
  exact Nat.le_add_left _ _

theorem finCount_le (n : Nat) (P : Fin n → Bool) : finCount n P ≤ n := by
  unfold finCount
  calc finSum n (fun i => if P i then 1 else 0)
      ≤ finSum n (fun _ => 1) := finSum_le (fun i => by cases P i <;> decide)
    _ = n * 1 := finSum_const n 1
    _ = n := Nat.mul_one n

theorem finCount_compl (n : Nat) (P : Fin n → Bool) :
    finCount n P + finCount n (fun i => !P i) = n := by
  unfold finCount
  rw [← finSum_add]
  have h : ∀ i : Fin n, (if P i then 1 else 0) + (if !P i then 1 else 0) = 1 := by
    intro i; cases P i <;> rfl
  rw [finSum_congr h, finSum_const, Nat.mul_one]

theorem finCount_pos_iff {n : Nat} (P : Fin n → Bool) :
    0 < finCount n P ↔ ∃ i : Fin n, P i = true := by
  induction n with
  | zero =>
    constructor
    · intro h; simp [finCount, finSum] at h
    · intro ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    unfold finCount
    simp only [finSum]
    constructor
    · intro h
      by_cases hlast : P (Fin.last n) = true
      · exact ⟨Fin.last n, hlast⟩
      · have hlast' : P (Fin.last n) = false := by cases hv : P (Fin.last n) <;> simp_all
        rw [hlast'] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        have ⟨i, hi⟩ := (ih (fun j => P j.castSucc)).mp h
        exact ⟨i.castSucc, hi⟩
    · intro ⟨i, hi⟩
      by_cases hlt : i.val < n
      · have hpos : 0 < finCount n (fun j => P j.castSucc) :=
          (ih (fun j => P j.castSucc)).mpr ⟨⟨i.val, hlt⟩, by
            have : (⟨i.val, hlt⟩ : Fin n).castSucc = i := Fin.ext rfl
            rw [this]; exact hi⟩
        unfold finCount at hpos
        dsimp only at hpos
        omega
      · have hlast : i = Fin.last n := by
          apply Fin.ext; simp only [Fin.val_last]; have := i.isLt; omega
        rw [← hlast, hi]
        simp only [↓reduceIte]
        omega

/-- Invariance of `finSum` under any bijection of `Fin n`. -/
theorem finSum_bijection {n : Nat} (e : Fin n → Fin n) (eInv : Fin n → Fin n)
    (hL : ∀ x, eInv (e x) = x) (hR : ∀ x, e (eInv x) = x) (f : Fin n → Nat) :
    finSum n (fun x => f (e x)) = finSum n f := by
  have h1 : ∀ x : Fin n, f (e x) = finSum n (fun y => if y = e x then f (e x) else 0) := by
    intro x; symm; exact finSum_single (e x) (f (e x))
  have h2 : ∀ x y : Fin n, (if y = e x then f (e x) else 0) = (if x = eInv y then f y else 0) := by
    intro x y
    by_cases h : y = e x
    · subst h; simp [hL]
    · have hx : x ≠ eInv y := by
        intro heq; apply h; rw [heq, hR]
      simp [h, hx]
  calc finSum n (fun x => f (e x))
      = finSum n (fun x => finSum n (fun y => if y = e x then f (e x) else 0)) :=
        finSum_congr h1
    _ = finSum n (fun x => finSum n (fun y => if x = eInv y then f y else 0)) := by
        apply finSum_congr; intro x; apply finSum_congr; intro y; exact h2 x y
    _ = finSum n (fun y => finSum n (fun x => if x = eInv y then f y else 0)) :=
        finSum_comm _
    _ = finSum n (fun y => f y) := by
        apply finSum_congr; intro y; exact finSum_single (eInv y) (f y)

theorem finCount_bijection {n : Nat} (e : Fin n → Fin n) (eInv : Fin n → Fin n)
    (hL : ∀ x, eInv (e x) = x) (hR : ∀ x, e (eInv x) = x) (P : Fin n → Bool) :
    finCount n (fun x => P (e x)) = finCount n P :=
  finSum_bijection e eInv hL hR (fun x => if P x then 1 else 0)

theorem finXor_false (n : Nat) : finXor n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finXor, ih]

theorem finXor_xor {n : Nat} (f g : Fin n → Bool) :
    finXor n (fun i => Bool.xor (f i) (g i)) = Bool.xor (finXor n f) (finXor n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finXor, ih]
    cases finXor n (fun i => f i.castSucc) <;>
    cases finXor n (fun i => g i.castSucc) <;>
    cases f (Fin.last n) <;>
    cases g (Fin.last n) <;> rfl

theorem finXor_single {n : Nat} (k : Fin n) (b : Bool) :
    finXor n (fun i => if i = k then b else false) = b := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finXor]
    by_cases hk : k.val < n
    · have hlast : Fin.last n ≠ k := by
        intro heq; have : n = k.val := congrArg Fin.val heq; omega
      simp only [hlast, ↓reduceIte, Bool.xor_false]
      have hcast : ∀ i : Fin n, (if i.castSucc = k then b else false) =
          (if i = ⟨k.val, hk⟩ then b else false) := by
        intro i
        by_cases h : i.val = k.val
        · have h1 : i.castSucc = k := Fin.ext h
          have h2 : i = ⟨k.val, hk⟩ := Fin.ext h
          simp [h2]
        · have h1 : i.castSucc ≠ k := fun heq => h (congrArg Fin.val heq)
          have h2 : i ≠ ⟨k.val, hk⟩ := fun heq => h (congrArg Fin.val heq)
          simp [h1, h2]
      rw [finXor_congr hcast]
      exact ih ⟨k.val, hk⟩
    · have hkval : k = Fin.last n := by
        apply Fin.ext; simp only [Fin.val_last]; have := k.isLt; omega
      simp only [hkval.symm, ↓reduceIte]
      have hzero : ∀ i : Fin n, (if i.castSucc = k then b else false) = false := by
        intro i
        have hne : i.castSucc ≠ k := by
          intro heq
          have : i.val = k.val := congrArg Fin.val heq
          have := i.isLt
          have hkv : k.val = n := by rw [hkval]; rfl
          omega
        simp [hne]
      rw [finXor_congr hzero, finXor_false, Bool.false_xor]

theorem finXor_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    finXor m (fun i => finXor n (fun j => f i j)) =
    finXor n (fun j => finXor m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finXor]
    symm; exact finXor_false n
  | succ m ih =>
    simp only [finXor]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finXor_xor]

/-- Vectors in F_2^n. -/
abbrev Vec (n : Nat) := Fin n → Bool

def vecZero (n : Nat) : Vec n := fun _ => false

def vecXor {n : Nat} (u v : Vec n) : Vec n := fun i => Bool.xor (u i) (v i)

def vecBasis {n : Nat} (k : Fin n) : Vec n := fun i => decide (i = k)

def vecWeight {n : Nat} (v : Vec n) : Nat := finCount n v

def vecDist {n : Nat} (u v : Vec n) : Nat := vecWeight (vecXor u v)

def innerProd {n : Nat} (u v : Vec n) : Bool := finXor n (fun i => u i && v i)

theorem vecXor_self {n : Nat} (u : Vec n) : vecXor u u = vecZero n := by
  funext i; simp [vecXor, vecZero]

theorem vecXor_comm {n : Nat} (u v : Vec n) : vecXor u v = vecXor v u := by
  funext i; simp [vecXor, Bool.xor_comm]

theorem vecXor_assoc {n : Nat} (u v w : Vec n) :
    vecXor (vecXor u v) w = vecXor u (vecXor v w) := by
  funext i; simp [vecXor]

theorem vecXor_zero_left {n : Nat} (u : Vec n) : vecXor (vecZero n) u = u := by
  funext i; simp [vecXor, vecZero]

theorem vecXor_zero_right {n : Nat} (u : Vec n) : vecXor u (vecZero n) = u := by
  funext i; simp [vecXor, vecZero]

theorem innerProd_comm {n : Nat} (u v : Vec n) : innerProd u v = innerProd v u := by
  unfold innerProd
  apply finXor_congr; intro i; exact Bool.and_comm _ _

theorem innerProd_zero_left {n : Nat} (v : Vec n) : innerProd (vecZero n) v = false := by
  unfold innerProd vecZero
  simp [finXor_false]

theorem innerProd_zero_right {n : Nat} (u : Vec n) : innerProd u (vecZero n) = false := by
  rw [innerProd_comm]; exact innerProd_zero_left u

theorem innerProd_xor_left {n : Nat} (u v w : Vec n) :
    innerProd (vecXor u v) w = Bool.xor (innerProd u w) (innerProd v w) := by
  unfold innerProd vecXor
  rw [← finXor_xor]
  apply finXor_congr; intro i
  cases u i <;> cases v i <;> cases w i <;> rfl

theorem innerProd_xor_right {n : Nat} (u v w : Vec n) :
    innerProd u (vecXor v w) = Bool.xor (innerProd u v) (innerProd u w) := by
  rw [innerProd_comm, innerProd_xor_left, innerProd_comm v u, innerProd_comm w u]

theorem innerProd_basis_right {n : Nat} (u : Vec n) (k : Fin n) :
    innerProd u (vecBasis k) = u k := by
  unfold innerProd vecBasis
  have h : ∀ i : Fin n, (u i && decide (i = k)) = (if i = k then u k else false) := by
    intro i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [finXor_congr h]
  exact finXor_single k (u k)

theorem innerProd_basis_left {n : Nat} (k : Fin n) (v : Vec n) :
    innerProd (vecBasis k) v = v k := by
  rw [innerProd_comm]; exact innerProd_basis_right v k

theorem vecDist_self {n : Nat} (u : Vec n) : vecDist u u = 0 := by
  unfold vecDist vecWeight finCount
  rw [vecXor_self]
  have h : ∀ i : Fin n, (if vecZero n i then 1 else 0) = 0 := fun _ => rfl
  rw [finSum_congr h, finSum_zero]

theorem vecDist_comm {n : Nat} (u v : Vec n) : vecDist u v = vecDist v u := by
  unfold vecDist; rw [vecXor_comm]

private theorem bool_xor_tri (a b c : Bool) :
    (if Bool.xor a c then 1 else 0) ≤
    (if Bool.xor a b then 1 else 0) + (if Bool.xor b c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem vecDist_triangle {n : Nat} (u v w : Vec n) :
    vecDist u w ≤ vecDist u v + vecDist v w := by
  unfold vecDist vecWeight finCount
  rw [← finSum_add]
  apply finSum_le
  intro i
  exact bool_xor_tri (u i) (v i) (w i)

theorem vecWeight_zero_iff {n : Nat} (v : Vec n) :
    vecWeight v = 0 ↔ v = vecZero n := by
  constructor
  · intro h
    funext i
    by_cases hv : v i = true
    · have hpos : 0 < vecWeight v := (finCount_pos_iff v).mpr ⟨i, hv⟩
      omega
    · cases hvi : v i <;> simp_all [vecZero]
  · intro h
    subst h
    unfold vecWeight finCount
    have h0 : ∀ i : Fin n, (if vecZero n i then 1 else 0) = 0 := fun _ => rfl
    rw [finSum_congr h0, finSum_zero]

/-- Binary encoding of `Vec k` into `Fin (2^k)`. -/
def vecToNat : {k : Nat} → Vec k → Nat
  | 0, _ => 0
  | k + 1, v => vecToNat (fun i : Fin k => v i.castSucc) + (if v (Fin.last k) then 2 ^ k else 0)

theorem vecToNat_lt : {k : Nat} → (v : Vec k) → vecToNat v < 2 ^ k
  | 0, _ => by simp [vecToNat]
  | k + 1, v => by
    simp only [vecToNat, Nat.pow_succ]
    have ih := vecToNat_lt (fun i : Fin k => v i.castSucc)
    cases v (Fin.last k) <;> simp <;> omega

def vecToFin {k : Nat} (v : Vec k) : Fin (2 ^ k) :=
  ⟨vecToNat v, vecToNat_lt v⟩

/-- Binary decoding of `Nat` into `Vec k`. -/
def natToVec (k : Nat) (x : Nat) : Vec k :=
  fun i => (x / 2 ^ i.val) % 2 == 1

def finToVec {k : Nat} (x : Fin (2 ^ k)) : Vec k :=
  natToVec k x.val

theorem div_pow_two_bit_low (k a b : Nat) (i : Fin k) :
    ((a + (if b = 1 then 2 ^ k else 0)) / 2 ^ i.val) % 2 = (a / 2 ^ i.val) % 2 := by
  by_cases hb : b = 1
  · simp only [hb, ↓reduceIte]
    have hpow : 2 ^ k = 2 ^ i.val * (2 * 2 ^ (k - 1 - i.val)) := by
      have hi : i.val < k := i.isLt
      have h1 : k = i.val + (1 + (k - 1 - i.val)) := by omega
      conv => lhs; rw [h1]
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
    rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val)]
    omega
  · simp [hb]

theorem div_pow_two_bit_high (k a : Nat) (ha : a < 2 ^ k) (bit : Bool) :
    ((a + (if bit then 2 ^ k else 0)) / 2 ^ k) % 2 = (if bit then 1 else 0) := by
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [Nat.div_eq_of_lt ha]
  · simp only [↓reduceIte]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have h1 : a + 2 ^ k = a + 2 ^ k * 1 := by simp
    rw [h1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha]

theorem finToVec_vecToFin : {k : Nat} → (v : Vec k) → finToVec (vecToFin v) = v
  | 0, v => by funext i; exact Fin.elim0 i
  | k + 1, v => by
    funext i
    unfold finToVec vecToFin natToVec
    simp only [vecToNat]
    have hlt := vecToNat_lt (fun j : Fin k => v j.castSucc)
    by_cases hi : i.val < k
    · have hb : (if v (Fin.last k) then 2 ^ k else 0) =
          (if (if v (Fin.last k) then 1 else 0) = 1 then 2 ^ k else 0) := by
        cases v (Fin.last k) <;> rfl
      rw [hb]
      have hlow := div_pow_two_bit_low k (vecToNat (fun j : Fin k => v j.castSucc))
        (if v (Fin.last k) then 1 else 0) ⟨i.val, hi⟩
      simp only [] at hlow
      rw [hlow]
      have ih := congrFun (finToVec_vecToFin (fun j : Fin k => v j.castSucc)) ⟨i.val, hi⟩
      unfold finToVec vecToFin natToVec at ih
      simp only [] at ih
      have hcast : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
      rw [hcast] at ih
      exact ih
    · have hlast : i.val = k := by have := i.isLt; omega
      have hi_eq : i = Fin.last k := Fin.ext hlast
      rw [hlast, div_pow_two_bit_high k _ hlt (v (Fin.last k)), hi_eq]
      cases v (Fin.last k) <;> rfl

theorem vecToNat_natToVec : (k : Nat) → (x : Nat) → x < 2 ^ k →
    vecToNat (natToVec k x) = x
  | 0, x, hx => by simp [vecToNat]; omega
  | k + 1, x, hx => by
    simp only [vecToNat]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hq : x / 2 ^ k < 2 := by
      have : x < 2 ^ k * 2 := by rw [← hpow]; exact hx
      exact Nat.div_lt_of_lt_mul (by omega)
    have hr : x % 2 ^ k < 2 ^ k := Nat.mod_lt x hpos
    have hdecomp : x = x % 2 ^ k + (x / 2 ^ k) * 2 ^ k := by
      have hdm := Nat.div_add_mod x (2 ^ k)
      rw [Nat.mul_comm] at hdm
      omega
    have hsub : (fun i : Fin k => natToVec (k + 1) x i.castSucc) = natToVec k (x % 2 ^ k) := by
      funext i
      unfold natToVec
      simp only [Fin.val_castSucc]
      have hdiv : (x / 2 ^ i.val) % 2 = ((x % 2 ^ k) / 2 ^ i.val) % 2 := by
        conv => lhs; rw [hdecomp]
        have hbit : (x / 2 ^ k) * 2 ^ k = if (x / 2 ^ k) = 1 then 2 ^ k else 0 := by
          match hqv : x / 2 ^ k with
          | 0 => simp
          | 1 => simp
          | m + 2 => omega
        rw [hbit]
        exact div_pow_two_bit_low k (x % 2 ^ k) (x / 2 ^ k) i
      rw [hdiv]
    rw [hsub, vecToNat_natToVec k (x % 2 ^ k) hr]
    unfold natToVec
    simp only [Fin.val_last]
    match hqv : x / 2 ^ k with
    | 0 =>
      simp only [Nat.zero_mod, beq_iff_eq, Nat.zero_ne_one, ↓reduceIte, Nat.add_zero]
      conv => rhs; rw [hdecomp]
      rw [hqv, Nat.zero_mul, Nat.add_zero]
    | 1 =>
      simp only [Nat.mod_succ, beq_self_eq_true, ↓reduceIte]
      conv => rhs; rw [hdecomp]
      rw [hqv, Nat.one_mul]
    | m + 2 => omega

theorem vecToFin_finToVec {k : Nat} (x : Fin (2 ^ k)) :
    vecToFin (finToVec x) = x := by
  apply Fin.ext
  exact vecToNat_natToVec k x.val x.isLt

/-- Key half-space lemma: a nonzero linear functional on F_2^k evaluates to `true`
    on exact half of F_2^k. -/
theorem innerProd_count_half {k : Nat} (s : Vec k) (hs : s ≠ vecZero k) :
    2 * finCount (2 ^ k) (fun x => innerProd s (finToVec x)) = 2 ^ k := by
  have hex : ∃ i : Fin k, s i = true := by
    by_cases h : ∃ i : Fin k, s i = true
    · exact h
    · exfalso; apply hs; funext i
      cases hsi : s i
      · rfl
      · exfalso; exact h ⟨i, hsi⟩
  obtain ⟨i, hi⟩ := hex
  -- Involution x ↦ x ⊕ e_i flips innerProd s (finToVec x)
  let flip : Fin (2 ^ k) → Fin (2 ^ k) :=
    fun x => vecToFin (vecXor (finToVec x) (vecBasis i))
  have hflip_inv : ∀ x, flip (flip x) = x := by
    intro x
    simp only [flip, finToVec_vecToFin, vecXor_assoc, vecXor_self, vecXor_zero_right,
      vecToFin_finToVec]
  have hflip_val : ∀ x, innerProd s (finToVec (flip x)) = !innerProd s (finToVec x) := by
    intro x
    simp only [flip, finToVec_vecToFin, innerProd_xor_right, innerProd_basis_right, hi]
    cases innerProd s (finToVec x) <;> rfl
  have heq : finCount (2 ^ k) (fun x => !innerProd s (finToVec x)) =
      finCount (2 ^ k) (fun x => innerProd s (finToVec x)) := by
    rw [← finCount_congr hflip_val]
    exact finCount_bijection flip flip hflip_inv hflip_inv (fun x => innerProd s (finToVec x))
  have htot := finCount_compl (2 ^ k) (fun x => innerProd s (finToVec x))
  omega

theorem innerProd_count_zero {k : Nat} :
    finCount (2 ^ k) (fun x => innerProd (vecZero k) (finToVec x)) = 0 := by
  unfold finCount
  have h : ∀ x : Fin (2 ^ k), (if innerProd (vecZero k) (finToVec x) then 1 else 0) = 0 := by
    intro x; rw [innerProd_zero_left]; rfl
  rw [finSum_congr h, finSum_zero]

/-! ## Section 2: Permutations, Flexible Hamming Distance, and Code Presentations -/

structure Perm (N : Nat) where
  toFun : Fin N → Fin N
  invFun : Fin N → Fin N
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Perm

def id (N : Nat) : Perm N where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def comp {N : Nat} (p q : Perm N) : Perm N where
  toFun := fun x => p.toFun (q.toFun x)
  invFun := fun x => q.invFun (p.invFun x)
  left_inv := fun x => by simp [p.left_inv, q.left_inv]
  right_inv := fun x => by simp [p.right_inv, q.right_inv]

def inv {N : Nat} (p : Perm N) : Perm N where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

def comm {N : Nat} (p q : Perm N) : Perm N :=
  comp (comp p q) (comp (inv p) (inv q))

theorem ext {N : Nat} {p q : Perm N} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  cases p with | mk pf pi pl pr =>
  cases q with | mk qf qi ql qr =>
  have hf : pf = qf := funext h
  subst hf
  have hi : pi = qi := by
    funext y
    have h1 := pr y
    have h2 := qr y
    calc pi y = qi (pf (pi y)) := (ql (pi y)).symm
      _ = qi y := by rw [h1]
  subst hi
  rfl

theorem comp_assoc {N : Nat} (p q r : Perm N) :
    comp (comp p q) r = comp p (comp q r) := by
  apply ext; intro x; rfl

theorem comp_id_left {N : Nat} (p : Perm N) : comp (id N) p = p := by
  apply ext; intro x; rfl

theorem comp_id_right {N : Nat} (p : Perm N) : comp p (id N) = p := by
  apply ext; intro x; rfl

end Perm

/-- Number of points `x : Fin N` where `p x = q x` (embedding `Fin N ↪ Fin M`). -/
def agreeCount {N M : Nat} (p : Perm N) (q : Perm M) (hNM : N ≤ M) : Nat :=
  finCount N (fun x => (p.toFun x).val == (q.toFun ⟨x.val, Nat.lt_of_lt_of_le x.isLt hNM⟩).val)

/-- Flexible normalized Hamming distance numerator (out of `M`):
    `d_h(p, q) = dhNum p q hNM / M`. -/
def dhNum {N M : Nat} (p : Perm N) (q : Perm M) (hNM : N ≤ M) : Nat :=
  M - agreeCount p q hNM

theorem agreeCount_le_N {N M : Nat} (p : Perm N) (q : Perm M) (hNM : N ≤ M) :
    agreeCount p q hNM ≤ N :=
  finCount_le N _

theorem dhNum_same {N : Nat} (p q : Perm N) :
    dhNum p q (Nat.le_refl N) = finCount N (fun x => !((p.toFun x).val == (q.toFun x).val)) := by
  unfold dhNum agreeCount
  have heq : finCount N (fun x => (p.toFun x).val == (q.toFun ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_refl N)⟩).val) =
      finCount N (fun x => (p.toFun x).val == (q.toFun x).val) := by
    apply finCount_congr; intro x; rfl
  rw [heq]
  have h := finCount_compl N (fun x => (p.toFun x).val == (q.toFun x).val)
  omega

theorem dhNum_le {N M : Nat} (p : Perm N) (q : Perm M) (hNM : N ≤ M) :
    dhNum p q hNM ≤ M :=
  Nat.sub_le M _

theorem dhNum_self_id {N : Nat} : dhNum (Perm.id N) (Perm.id N) (Nat.le_refl N) = 0 := by
  rw [dhNum_same]
  unfold finCount
  have h : ∀ x : Fin N, (if !((Perm.id N).toFun x).val == ((Perm.id N).toFun x).val then 1 else 0) = 0 := by
    intro x; simp [Perm.id]
  rw [finSum_congr h, finSum_zero]

theorem dhNum_eq_zero_of_eq {N : Nat} {p q : Perm N} (h : p = q) :
    dhNum p q (Nat.le_refl N) = 0 := by
  subst h
  rw [dhNum_same]
  unfold finCount
  have h0 : ∀ x : Fin N, (if !((p.toFun x).val == (p.toFun x).val) then 1 else 0) = 0 := by
    intro x; simp
  rw [finSum_congr h0, finSum_zero]

theorem dhNum_fpf_id {N : Nat} (p : Perm N) (hfpf : ∀ x : Fin N, p.toFun x ≠ x) :
    dhNum p (Perm.id N) (Nat.le_refl N) = N := by
  rw [dhNum_same]
  unfold finCount
  have h1 : ∀ x : Fin N, (if !((p.toFun x).val == ((Perm.id N).toFun x).val) then 1 else 0) = 1 := by
    intro x
    have hne : (p.toFun x).val ≠ x.val := fun heq => hfpf x (Fin.ext heq)
    simp [Perm.id, hne]
  rw [finSum_congr h1, finSum_const, Nat.mul_one]

/-- Evaluate the word `∏_{j : w j = true} gens j` in `Perm N`. -/
def evalWord : {n N : Nat} → (Fin n → Perm N) → Vec n → Perm N
  | 0, N, _, _ => Perm.id N
  | n + 1, N, gens, w =>
    Perm.comp
      (evalWord (fun j : Fin n => gens j.castSucc) (fun j : Fin n => w j.castSucc))
      (if w (Fin.last n) then gens (Fin.last n) else Perm.id N)

/-- Binary parity-check matrix `A ∈ M_{m × n}(F_2)`. -/
abbrev MatrixF2 (m n : Nat) := Fin m → Vec n

def inCode {m n : Nat} (A : MatrixF2 m n) (v : Vec n) : Prop :=
  ∀ i : Fin m, innerProd (A i) v = false

def syndromeWeight {m n : Nat} (A : MatrixF2 m n) (v : Vec n) : Nat :=
  finCount m (fun i => innerProd (A i) v)

def HasMinDist {m n : Nat} (A : MatrixF2 m n) (d : Nat) : Prop :=
  ∀ v : Vec n, inCode A v → v ≠ vecZero n → d ≤ vecWeight v

/-- `A` is `(p / q)`-locally testable: for every `v ∈ F_2^n`, there exists `c ∈ Ker(A)`
    with `(p / q) * (vecDist v c / n) ≤ syndromeWeight A v / m`. -/
def IsLocallyTestable {m n : Nat} (A : MatrixF2 m n) (p q : Nat) : Prop :=
  ∀ v : Vec n, ∃ c : Vec n, inCode A c ∧ p * m * vecDist v c ≤ q * n * syndromeWeight A v

/-- A map `φ : Fin n → Perm N` is an exact homomorphism of the presentation `P_A`
    (Problem 6.10 of arXiv:2311.06706) if all order-2, commutation, and linear
    relations of `A` hold. -/
def IsCodeHom {m n N : Nat} (A : MatrixF2 m n) (φ : Fin n → Perm N) : Prop :=
  (∀ j : Fin n, Perm.comp (φ j) (φ j) = Perm.id N) ∧
  (∀ i j : Fin n, Perm.comp (φ i) (φ j) = Perm.comp (φ j) (φ i)) ∧
  (∀ i : Fin m, evalWord φ (A i) = Perm.id N)

/-! ## Section 3: Theorem B1 — Sharp Constant-Distance Instability of P_0 via E_r -/

def erVec (r : Nat) (x : Vec (2 * r + 1)) : Vec (2 * r) :=
  fun i => x i.castSucc

def erBit (r : Nat) (x : Vec (2 * r + 1)) : Bool :=
  x (Fin.last (2 * r))

def erPack (r : Nat) (u : Vec (2 * r)) (a : Bool) : Vec (2 * r + 1) :=
  fun i => if h : i.val < 2 * r then u ⟨i.val, h⟩ else a

theorem erVec_erPack (r : Nat) (u : Vec (2 * r)) (a : Bool) :
    erVec r (erPack r u a) = u := by
  funext i
  unfold erVec erPack
  simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]

theorem erBit_erPack (r : Nat) (u : Vec (2 * r)) (a : Bool) :
    erBit r (erPack r u a) = a := by
  unfold erBit erPack
  simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]

theorem erPack_erVec_erBit (r : Nat) (x : Vec (2 * r + 1)) :
    erPack r (erVec r x) (erBit r x) = x := by
  funext i
  unfold erPack erVec erBit
  by_cases h : i.val < 2 * r
  · simp only [h, ↓reduceDIte]
    have : (⟨i.val, h⟩ : Fin (2 * r)).castSucc = i := Fin.ext rfl
    rw [this]
  · simp only [h, ↓reduceDIte]
    have hlast : Fin.last (2 * r) = i := by
      apply Fin.ext; simp only [Fin.val_last]; have := i.isLt; omega
    rw [hlast]

/-- Bilinear form `B(u, v) = ∑_{t=0}^{r-1} u_{2t} v_{2t+1}` over F_2. -/
def erBilinear (r : Nat) (u v : Vec (2 * r)) : Bool :=
  finXor r (fun t => u ⟨2 * t.val, by omega⟩ && v ⟨2 * t.val + 1, by omega⟩)

theorem erBilinear_xor_right (r : Nat) (u v w : Vec (2 * r)) :
    erBilinear r u (vecXor v w) = Bool.xor (erBilinear r u v) (erBilinear r u w) := by
  unfold erBilinear vecXor
  rw [← finXor_xor]
  apply finXor_congr; intro t
  cases u ⟨2 * t.val, by omega⟩ <;>
  cases v ⟨2 * t.val + 1, by omega⟩ <;>
  cases w ⟨2 * t.val + 1, by omega⟩ <;> rfl

theorem erBilinear_basis_self (r : Nat) (j : Fin (2 * r)) :
    erBilinear r (vecBasis j) (vecBasis j) = false := by
  unfold erBilinear vecBasis
  have h : ∀ t : Fin r,
      (decide (⟨2 * t.val, by omega⟩ = j) && decide (⟨2 * t.val + 1, by omega⟩ = j)) = false := by
    intro t
    by_cases h1 : (⟨2 * t.val, by omega⟩ : Fin (2 * r)) = j
    · have h2 : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * r)) ≠ j := by
        intro heq
        have hv1 : 2 * t.val = j.val := congrArg Fin.val h1
        have hv2 : 2 * t.val + 1 = j.val := congrArg Fin.val heq
        omega
      simp [h1, h2]
    · simp [h1]
  rw [finXor_congr h, finXor_false]

theorem erBilinear_basis_pair (r : Nat) (i j : Fin (2 * r)) :
    Bool.xor (erBilinear r (vecBasis i) (vecBasis j))
             (erBilinear r (vecBasis j) (vecBasis i)) =
    (decide (i.val / 2 = j.val / 2) && decide (i ≠ j)) := by
  have hterm : ∀ a b : Fin (2 * r),
      erBilinear r (vecBasis a) (vecBasis b) =
      (decide (a.val % 2 = 0) && decide (b.val = a.val + 1)) := by
    intro a b
    unfold erBilinear vecBasis
    by_cases hcond : a.val % 2 = 0 ∧ b.val = a.val + 1
    · obtain ⟨ha, hb⟩ := hcond
      have htlt : a.val / 2 < r := by omega
      let t0 : Fin r := ⟨a.val / 2, htlt⟩
      have hsingle : ∀ t : Fin r,
          (decide (⟨2 * t.val, by omega⟩ = a) && decide (⟨2 * t.val + 1, by omega⟩ = b)) =
          (if t = t0 then true else false) := by
        intro t
        by_cases ht : t = t0
        · subst ht
          have h1 : (⟨2 * t0.val, by omega⟩ : Fin (2 * r)) = a := by
            apply Fin.ext; simp [t0]; omega
          have h2 : (⟨2 * t0.val + 1, by omega⟩ : Fin (2 * r)) = b := by
            apply Fin.ext; simp [t0]; omega
          simp [h1, h2]
        · have hne : (⟨2 * t.val, by omega⟩ : Fin (2 * r)) ≠ a := by
            intro heq
            have hv : 2 * t.val = a.val := congrArg Fin.val heq
            apply ht; apply Fin.ext; simp [t0]; omega
          simp [ht, hne]
      rw [finXor_congr hsingle, finXor_single]
      simp [ha, hb]
    · have hzero : ∀ t : Fin r,
          (decide (⟨2 * t.val, by omega⟩ = a) && decide (⟨2 * t.val + 1, by omega⟩ = b)) = false := by
        intro t
        by_cases h1 : (⟨2 * t.val, by omega⟩ : Fin (2 * r)) = a
        · have hv1 : 2 * t.val = a.val := congrArg Fin.val h1
          have h2 : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * r)) ≠ b := by
            intro heq
            have hv2 : 2 * t.val + 1 = b.val := congrArg Fin.val heq
            apply hcond; exact ⟨by omega, by omega⟩
          simp [h2]
        · simp [h1]
      rw [finXor_congr hzero, finXor_false]
      by_cases ha : a.val % 2 = 0
      · have hb : b.val ≠ a.val + 1 := fun h => hcond ⟨ha, h⟩
        simp [ha, hb]
      · simp [ha]
  rw [hterm i j, hterm j i]
  by_cases hsame : i.val / 2 = j.val / 2
  · by_cases heq : i = j
    · subst heq; simp
    · have hvalne : i.val ≠ j.val := fun h => heq (Fin.ext h)
      by_cases hi0 : i.val % 2 = 0
      · have hj1 : j.val = i.val + 1 := by omega
        have hj0 : ¬(j.val % 2 = 0) := by omega
        have hl : (decide (i.val % 2 = 0) && decide (j.val = i.val + 1)) = true := by simp [hi0, hj1]
        have hr : (decide (j.val % 2 = 0) && decide (i.val = j.val + 1)) = false := by simp [hj0]
        have hrhs : (decide (i.val / 2 = j.val / 2) && decide (i ≠ j)) = true := by simp [hsame, heq]
        rw [hl, hr, hrhs]; rfl
      · have hj0 : j.val % 2 = 0 := by omega
        have hi1 : i.val = j.val + 1 := by omega
        have hl : (decide (i.val % 2 = 0) && decide (j.val = i.val + 1)) = false := by simp [hi0]
        have hr : (decide (j.val % 2 = 0) && decide (i.val = j.val + 1)) = true := by simp [hj0, hi1]
        have hrhs : (decide (i.val / 2 = j.val / 2) && decide (i ≠ j)) = true := by simp [hsame, heq]
        rw [hl, hr, hrhs]; rfl
  · have hne1 : j.val ≠ i.val + 1 ∨ i.val % 2 ≠ 0 := by omega
    have hne2 : i.val ≠ j.val + 1 ∨ j.val % 2 ≠ 0 := by omega
    simp only [hsame, decide_false, Bool.false_and]
    rcases hne1 with h1 | h1 <;> rcases hne2 with h2 | h2 <;> simp [h1, h2]

def erGenVec (r : Nat) (j : Fin (2 * r)) (x : Vec (2 * r + 1)) : Vec (2 * r + 1) :=
  erPack r (vecXor (vecBasis j) (erVec r x))
           (Bool.xor (erBit r x) (erBilinear r (vecBasis j) (erVec r x)))

theorem erGenVec_invol (r : Nat) (j : Fin (2 * r)) (x : Vec (2 * r + 1)) :
    erGenVec r j (erGenVec r j x) = x := by
  unfold erGenVec
  rw [erVec_erPack, erBit_erPack, erBilinear_xor_right, erBilinear_basis_self, Bool.false_xor]
  rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]
  have hbit : Bool.xor (Bool.xor (erBit r x) (erBilinear r (vecBasis j) (erVec r x)))
                       (erBilinear r (vecBasis j) (erVec r x)) = erBit r x := by
    cases erBit r x <;> cases erBilinear r (vecBasis j) (erVec r x) <;> rfl
  rw [hbit, erPack_erVec_erBit]

/-- Left-multiplication permutation by generator `(e_j, 0) ∈ E_r` in `Perm (2^(2r+1))`. -/
def erGen (r : Nat) (j : Fin (2 * r)) : Perm (2 ^ (2 * r + 1)) where
  toFun := fun x => vecToFin (erGenVec r j (finToVec x))
  invFun := fun x => vecToFin (erGenVec r j (finToVec x))
  left_inv := fun x => by simp [finToVec_vecToFin, erGenVec_invol, vecToFin_finToVec]
  right_inv := fun x => by simp [finToVec_vecToFin, erGenVec_invol, vecToFin_finToVec]

/-- Theorem B1 (part 1): All order-2 relations hold identically for `erGen r` (`eps_ord = 0`). -/
theorem er_order_two (r : Nat) (j : Fin (2 * r)) :
    Perm.comp (erGen r j) (erGen r j) = Perm.id (2 ^ (2 * r + 1)) := by
  apply Perm.ext; intro x
  simp [Perm.comp, Perm.id, erGen, finToVec_vecToFin, erGenVec_invol, vecToFin_finToVec]

theorem erGen_comm_apply (r : Nat) (i j : Fin (2 * r)) (x : Fin (2 ^ (2 * r + 1))) :
    (Perm.comm (erGen r i) (erGen r j)).toFun x =
    vecToFin (erPack r (erVec r (finToVec x))
      (Bool.xor (erBit r (finToVec x))
        (Bool.xor (erBilinear r (vecBasis i) (vecBasis j))
                  (erBilinear r (vecBasis j) (vecBasis i))))) := by
  simp only [Perm.comm, Perm.comp, Perm.inv, erGen, finToVec_vecToFin]
  apply congrArg vecToFin
  unfold erGenVec
  simp only [erVec_erPack, erBit_erPack, erBilinear_xor_right, erBilinear_basis_self]
  have hvec : vecXor (vecBasis i) (vecXor (vecBasis j) (vecXor (vecBasis i) (vecXor (vecBasis j) (erVec r (finToVec x))))) =
      erVec r (finToVec x) := by
    funext t; simp only [vecXor]
    cases vecBasis i t <;> cases vecBasis j t <;> cases erVec r (finToVec x) t <;> rfl
  rw [hvec]
  congr 1
  generalize erBit r (finToVec x) = b0
  generalize erBilinear r (vecBasis j) (erVec r (finToVec x)) = b1
  generalize erBilinear r (vecBasis i) (erVec r (finToVec x)) = b2
  generalize erBilinear r (vecBasis i) (vecBasis j) = c1
  generalize erBilinear r (vecBasis j) (vecBasis i) = c2
  cases b0 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

theorem erGen_comm_pair_fpf (r : Nat) (i j : Fin (2 * r))
    (hpair : i.val / 2 = j.val / 2) (hne : i ≠ j) :
    ∀ x : Fin (2 ^ (2 * r + 1)), (Perm.comm (erGen r i) (erGen r j)).toFun x ≠ x := by
  intro x heq
  rw [erGen_comm_apply, erBilinear_basis_pair] at heq
  have htrue : (decide (i.val / 2 = j.val / 2) && decide (i ≠ j)) = true := by
    simp [hpair, hne]
  rw [htrue] at heq
  have hv := congrArg (fun z => erBit r (finToVec z)) heq
  simp only [finToVec_vecToFin, erBit_erPack] at hv
  cases h : erBit r (finToVec x) <;> simp [h] at hv

theorem erGen_comm_other_id (r : Nat) (i j : Fin (2 * r))
    (hnot : ¬(i.val / 2 = j.val / 2 ∧ i ≠ j)) :
    Perm.comm (erGen r i) (erGen r j) = Perm.id (2 ^ (2 * r + 1)) := by
  apply Perm.ext; intro x
  rw [erGen_comm_apply, erBilinear_basis_pair]
  have hfalse : (decide (i.val / 2 = j.val / 2) && decide (i ≠ j)) = false := by
    by_cases h1 : i.val / 2 = j.val / 2
    · have h2 : i = j := by
        by_cases hne : i ≠ j
        · exfalso; exact hnot ⟨h1, hne⟩
        · exact Classical.byContradiction (fun h => hne h)
      simp [h2]
    · simp [h1]
  rw [hfalse, Bool.xor_false, erPack_erVec_erBit, vecToFin_finToVec]
  rfl

/-- Theorem B1 (part 2): Exact commutator defect numerator is `(2 * r) * 2^(2r+1)`,
    so `eps_comm(f_r) = 1 / (2 * r) = 1 / n`. -/
theorem er_comm_defect (r : Nat) :
    finSum (2 * r) (fun i => finSum (2 * r) (fun j =>
      dhNum (Perm.comm (erGen r i) (erGen r j)) (Perm.id _) (Nat.le_refl _))) =
    (2 * r) * 2 ^ (2 * r + 1) := by
  have hinner : ∀ i : Fin (2 * r),
      finSum (2 * r) (fun j =>
        dhNum (Perm.comm (erGen r i) (erGen r j)) (Perm.id _) (Nat.le_refl _)) =
      2 ^ (2 * r + 1) := by
    intro i
    let mate : Fin (2 * r) :=
      if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
    have hmate_pair : i.val / 2 = mate.val / 2 := by
      dsimp only [mate]
      by_cases h : i.val % 2 = 0 <;> simp [h] <;> omega
    have hmate_ne : i ≠ mate := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [mate] at hv
      by_cases h : i.val % 2 = 0 <;> simp [h] at hv <;> omega
    have hterm : ∀ j : Fin (2 * r),
        dhNum (Perm.comm (erGen r i) (erGen r j)) (Perm.id _) (Nat.le_refl _) =
        (if j = mate then 2 ^ (2 * r + 1) else 0) := by
      intro j
      by_cases hj : j = mate
      · subst hj
        simp only [↓reduceIte]
        exact dhNum_fpf_id _ (erGen_comm_pair_fpf r i mate hmate_pair hmate_ne)
      · simp only [hj, ↓reduceIte]
        have hnot : ¬(i.val / 2 = j.val / 2 ∧ i ≠ j) := by
          intro ⟨hp, hne⟩
          apply hj
          apply Fin.ext
          have hvne : i.val ≠ j.val := fun h => hne (Fin.ext h)
          dsimp only [mate]
          by_cases h : i.val % 2 = 0 <;> simp [h] <;> omega
        rw [erGen_comm_other_id r i j hnot]
        exact dhNum_self_id
    rw [finSum_congr hterm, finSum_single]
  rw [finSum_congr hinner, finSum_const]

/-- Key pair inequality for flexible Hamming distance:
    if `p, q : Perm N` satisfy `p(q(x)) ≠ q(p(x))` for every `x : Fin N`,
    and `p', q' : Perm M` (`N ≤ M`) commute (`p' ∘ q' = q' ∘ p'`), then
    `2 * (dhNum p p' hNM + dhNum q q' hNM) ≥ M`. -/
theorem er_pair_flexible_bound {N M : Nat} (hNM : N ≤ M)
    (p q : Perm N) (p' q' : Perm M)
    (hfpf : ∀ x : Fin N, p.toFun (q.toFun x) ≠ q.toFun (p.toFun x))
    (hcomm : Perm.comp p' q' = Perm.comp q' p') :
    M ≤ 2 * (dhNum p p' hNM + dhNum q q' hNM) := by
  let disP : Fin N → Bool := fun x =>
    !((p.toFun x).val == (p'.toFun ⟨x.val, Nat.lt_of_lt_of_le x.isLt hNM⟩).val)
  let disQ : Fin N → Bool := fun x =>
    !((q.toFun x).val == (q'.toFun ⟨x.val, Nat.lt_of_lt_of_le x.isLt hNM⟩).val)
  -- For every x : Fin N, at least one of disP x, disQ x, disP (q x), disQ (p x) is true
  have hpoint : ∀ x : Fin N,
      1 ≤ (if disP x then 1 else 0) + (if disQ x then 1 else 0) +
          (if disP (q.toFun x) then 1 else 0) + (if disQ (p.toFun x) then 1 else 0) := by
    intro x
    by_cases h1 : disP x = true
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : disQ x = true
      · simp only [h2, ↓reduceIte]; omega
      · by_cases h3 : disP (q.toFun x) = true
        · simp only [h3, ↓reduceIte]; omega
        · by_cases h4 : disQ (p.toFun x) = true
          · simp only [h4, ↓reduceIte]; omega
          · exfalso
            have hp1 : (p.toFun x).val = (p'.toFun ⟨x.val, Nat.lt_of_lt_of_le x.isLt hNM⟩).val := by
              cases hv : ((p.toFun x).val == (p'.toFun ⟨x.val, Nat.lt_of_lt_of_le x.isLt hNM⟩).val)
              · exfalso; apply h1; simp [disP, hv]
              · exact beq_iff_eq.mp hv
            have hq1 : (q.toFun x).val = (q'.toFun ⟨x.val, Nat.lt_of_lt_of_le x.isLt hNM⟩).val := by
              cases hv : ((q.toFun x).val == (q'.toFun ⟨x.val, Nat.lt_of_lt_of_le x.isLt hNM⟩).val)
              · exfalso; apply h2; simp [disQ, hv]
              · exact beq_iff_eq.mp hv
            have hp2 : (p.toFun (q.toFun x)).val =
                (p'.toFun ⟨(q.toFun x).val, Nat.lt_of_lt_of_le (q.toFun x).isLt hNM⟩).val := by
              cases hv : ((p.toFun (q.toFun x)).val ==
                  (p'.toFun ⟨(q.toFun x).val, Nat.lt_of_lt_of_le (q.toFun x).isLt hNM⟩).val)
              · exfalso; apply h3; simp [disP, hv]
              · exact beq_iff_eq.mp hv
            have hq2 : (q.toFun (p.toFun x)).val =
                (q'.toFun ⟨(p.toFun x).val, Nat.lt_of_lt_of_le (p.toFun x).isLt hNM⟩).val := by
              cases hv : ((q.toFun (p.toFun x)).val ==
                  (q'.toFun ⟨(p.toFun x).val, Nat.lt_of_lt_of_le (p.toFun x).isLt hNM⟩).val)
              · exfalso; apply h4; simp [disQ, hv]
              · exact beq_iff_eq.mp hv
            have hc := congrArg (fun perm => (perm.toFun ⟨x.val, Nat.lt_of_lt_of_le x.isLt hNM⟩).val) hcomm
            simp only [Perm.comp] at hc
            have hfin_q : (⟨(q.toFun x).val, Nat.lt_of_lt_of_le (q.toFun x).isLt hNM⟩ : Fin M) =
                q'.toFun ⟨x.val, Nat.lt_of_lt_of_le x.isLt hNM⟩ := Fin.ext hq1
            have hfin_p : (⟨(p.toFun x).val, Nat.lt_of_lt_of_le (p.toFun x).isLt hNM⟩ : Fin M) =
                p'.toFun ⟨x.val, Nat.lt_of_lt_of_le x.isLt hNM⟩ := Fin.ext hp1
            apply hfpf x
            apply Fin.ext
            rw [hp2, hq2, hfin_q, hfin_p, hc]
  -- Sum hpoint over x : Fin N
  have hsum : N ≤ finCount N disP + finCount N disQ +
      finCount N (fun x => disP (q.toFun x)) + finCount N (fun x => disQ (p.toFun x)) := by
    have h1 := finSum_le hpoint
    rw [finSum_const, Nat.mul_one, finSum_add, finSum_add, finSum_add] at h1
    exact h1
  -- Bijection invariance for q and p
  have hbijP : finCount N (fun x => disP (q.toFun x)) = finCount N disP :=
    finCount_bijection q.toFun q.invFun q.left_inv q.right_inv disP
  have hbijQ : finCount N (fun x => disQ (p.toFun x)) = finCount N disQ :=
    finCount_bijection p.toFun p.invFun p.left_inv p.right_inv disQ
  rw [hbijP, hbijQ] at hsum
  -- Relate finCount N disP to agreeCount p p' hNM
  have hcomplP : agreeCount p p' hNM + finCount N disP = N :=
    finCount_compl N _
  have hcomplQ : agreeCount q q' hNM + finCount N disQ = N :=
    finCount_compl N _
  unfold dhNum
  omega

/-- Theorem B1 (part 3): For every `r : Nat`, every `M ≥ 2^(2r+1)`, and EVERY
    commuting tuple `φ : Fin (2*r) → Perm M`, the flexible normalized Hamming
    distance satisfies `d_h(f_r, φ) ≥ 1 / 4`, i.e.,
    `4 * ∑_j dhNum (erGen r j) (φ j) hNM ≥ (2 * r) * M`. -/
theorem er_flexible_dist_lower_bound (r M : Nat) (hNM : 2 ^ (2 * r + 1) ≤ M)
    (φ : Fin (2 * r) → Perm M)
    (hcomm : ∀ i j : Fin (2 * r), Perm.comp (φ i) (φ j) = Perm.comp (φ j) (φ i)) :
    (2 * r) * M ≤ 4 * finSum (2 * r) (fun j => dhNum (erGen r j) (φ j) hNM) := by
  -- Pair up (2*t, 2*t+1) for t : Fin r
  have hsplit : ∀ k : Nat, ∀ f : Fin (2 * k) → Nat,
      finSum (2 * k) f =
      finSum k (fun t => f ⟨2 * t.val, by omega⟩ + f ⟨2 * t.val + 1, by omega⟩) := by
    intro k
    induction k with
    | zero => intro f; rfl
    | succ k ih =>
      intro f
      change finSum (2 * k + 1 + 1) f = _
      simp only [finSum]
      have hsub := ih (fun i => f i.castSucc.castSucc)
      rw [hsub]
      rw [Nat.add_assoc]
      rfl
  rw [hsplit r]
  have hpair_le : ∀ t : Fin r,
      M ≤ 2 * (dhNum (erGen r ⟨2 * t.val, by omega⟩) (φ ⟨2 * t.val, by omega⟩) hNM +
               dhNum (erGen r ⟨2 * t.val + 1, by omega⟩) (φ ⟨2 * t.val + 1, by omega⟩) hNM) := by
    intro t
    let i0 : Fin (2 * r) := ⟨2 * t.val, by omega⟩
    let j0 : Fin (2 * r) := ⟨2 * t.val + 1, by omega⟩
    have hdiv : i0.val / 2 = j0.val / 2 := by simp [i0, j0]; omega
    have hne : i0 ≠ j0 := by intro h; have := congrArg Fin.val h; simp [i0, j0] at this
    have hfpf_comm := erGen_comm_pair_fpf r i0 j0 hdiv hne
    have hfpf : ∀ x, (erGen r i0).toFun ((erGen r j0).toFun x) ≠
                     (erGen r j0).toFun ((erGen r i0).toFun x) := by
      intro x heq
      apply hfpf_comm x
      have hinv_i : (erGen r i0).invFun = (erGen r i0).toFun := rfl
      have hinv_j : (erGen r j0).invFun = (erGen r j0).toFun := rfl
      simp only [Perm.comm, Perm.comp, Perm.inv, hinv_i, hinv_j]
      rw [heq]
      have h1 := (erGen r j0).left_inv ((erGen r i0).toFun x)
      rw [hinv_j] at h1
      rw [h1]
      have h2 := (erGen r i0).left_inv x
      rw [hinv_i] at h2
      exact h2
    exact er_pair_flexible_bound hNM (erGen r i0) (erGen r j0) (φ i0) (φ j0) hfpf (hcomm i0 j0)
  have hsum := finSum_le hpair_le
  rw [finSum_const, finSum_mul_left] at hsum
  rw [Nat.mul_assoc]
  omega

/-! ## Section 4: Theorem B2 — 2-Step Nilpotent Blocking by Code Minimum Distance -/

/-- Theorem B2: If `A ∈ M_{m × n}(F_2)` has minimum distance `d`, `v : Fin n → Vec k`
    satisfies all linear relations of `A`, and `ω : Vec k → Vec k → Bool` is any
    bi-additive form (the commutator pairing of any 2-step nilpotent central extension
    projected onto any functional `χ : Z → F_2`), then EITHER `ω(v_i, v_j) = 0` for
    all `i, j` (abelian) OR at least `d^2` pairs `(i, j)` have `ω(v_i, v_j) = 1`
    (i.e. `eps_comm ≥ delta^2`). -/
theorem nilpotent_blocking_delta_sq {m n k d : Nat}
    (A : MatrixF2 m n) (hdist : HasMinDist A d)
    (v : Fin n → Vec k)
    (hlin : ∀ i : Fin m, ∀ t : Fin k, finXor n (fun j => A i j && v j t) = false)
    (ω : Vec k → Vec k → Bool)
    (hω_zero_l : ∀ y, ω (vecZero k) y = false)
    (hω_zero_r : ∀ x, ω x (vecZero k) = false)
    (hω_xor_l : ∀ x1 x2 y, ω (vecXor x1 x2) y = Bool.xor (ω x1 y) (ω x2 y))
    (hω_xor_r : ∀ x y1 y2, ω x (vecXor y1 y2) = Bool.xor (ω x y1) (ω x y2)) :
    (∀ i j : Fin n, ω (v i) (v j) = false) ∨
    d * d ≤ finSum n (fun j => finCount n (fun i => ω (v i) (v j))) := by
  -- Helper: any vector in F_2^k expands in the standard basis
  have hlin_l : ∀ (row : Vec n) (y : Vec k),
      (∀ t : Fin k, finXor n (fun i => row i && v i t) = false) →
      finXor n (fun i => row i && ω (v i) y) = false := by
    intro row y hrow
    -- Express ω(x, y) = ∑_t x_t * ω(e_t, y)
    have hexpand : ∀ x : Vec k, ω x y = finXor k (fun t => x t && ω (vecBasis t) y) := by
      intro x
      -- Prove by induction on prefix length s ≤ k
      suffices h : ∀ s : Nat, s ≤ k →
          ω (fun t : Fin k => if t.val < s then x t else false) y =
          finXor k (fun t : Fin k => if t.val < s then x t && ω (vecBasis t) y else false) by
        have hk := h k (Nat.le_refl k)
        have h1 : (fun t : Fin k => if t.val < k then x t else false) = x := by
          funext t; simp [t.isLt]
        have h2 : (fun t : Fin k => if t.val < k then x t && ω (vecBasis t) y else false) =
            (fun t : Fin k => x t && ω (vecBasis t) y) := by
          funext t; simp [t.isLt]
        rw [h1, h2] at hk
        exact hk
      intro s
      induction s with
      | zero =>
        intro _
        have h0 : (fun t : Fin k => if t.val < 0 then x t else false) = vecZero k := by
          funext t; simp [vecZero]
        have h0' : (fun t : Fin k => if t.val < 0 then x t && ω (vecBasis t) y else false) =
            (fun _ => false) := by
          funext t; simp
        rw [h0, h0', hω_zero_l, finXor_false]
      | succ s ih =>
        intro hs
        have hsplit : (fun t : Fin k => if t.val < s + 1 then x t else false) =
            vecXor (fun t : Fin k => if t.val < s then x t else false)
                   (if x ⟨s, hs⟩ then vecBasis ⟨s, hs⟩ else vecZero k) := by
          funext t
          unfold vecXor vecBasis vecZero
          by_cases hlt : t.val < s
          · have hlt1 : t.val < s + 1 := by omega
            have hne : t ≠ ⟨s, hs⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            cases hx : x ⟨s, hs⟩ <;> simp [hlt, hlt1, hne]
          · by_cases heq : t.val = s
            · have ht : t = ⟨s, hs⟩ := Fin.ext heq
              have hlt1 : t.val < s + 1 := by omega
              subst ht
              cases hx : x ⟨s, hs⟩ <;> simp [hlt, hlt1]
            · have hlt1 : ¬(t.val < s + 1) := by omega
              have hne : t ≠ ⟨s, hs⟩ := fun h => heq (congrArg Fin.val h)
              cases hx : x ⟨s, hs⟩ <;> simp [hlt, hlt1, hne]
        rw [hsplit, hω_xor_l, ih (by omega)]
        have hsingle_ω : ω (if x ⟨s, hs⟩ then vecBasis ⟨s, hs⟩ else vecZero k) y =
            (x ⟨s, hs⟩ && ω (vecBasis ⟨s, hs⟩) y) := by
          cases x ⟨s, hs⟩
          · simp [hω_zero_l]
          · simp
        rw [hsingle_ω]
        have hxor_rhs : (fun t : Fin k => if t.val < s + 1 then x t && ω (vecBasis t) y else false) =
            (fun t : Fin k => Bool.xor
              (if t.val < s then x t && ω (vecBasis t) y else false)
              (if t = ⟨s, hs⟩ then x ⟨s, hs⟩ && ω (vecBasis ⟨s, hs⟩) y else false)) := by
          funext t
          by_cases hlt : t.val < s
          · have hlt1 : t.val < s + 1 := by omega
            have hne : t ≠ ⟨s, hs⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [hlt, hlt1, hne]
          · by_cases heq : t.val = s
            · have ht : t = ⟨s, hs⟩ := Fin.ext heq
              subst ht; simp
            · have hlt1 : ¬(t.val < s + 1) := by omega
              have hne : t ≠ ⟨s, hs⟩ := fun h => heq (congrArg Fin.val h)
              simp [hlt, hlt1, hne]
        rw [hxor_rhs, finXor_xor, finXor_single]
    have hrewrite : (fun i : Fin n => row i && ω (v i) y) =
        (fun i : Fin n => finXor k (fun t : Fin k => (row i && v i t) && ω (vecBasis t) y)) := by
      funext i
      rw [hexpand (v i)]
      cases row i
      · simp [finXor_false]
      · simp
    rw [hrewrite, finXor_comm]
    have hzero : ∀ t : Fin k, finXor n (fun i => (row i && v i t) && ω (vecBasis t) y) = false := by
      intro t
      cases ω (vecBasis t) y
      · simp [finXor_false]
      · simp [hrow t]
    rw [finXor_congr hzero, finXor_false]
  -- Symmetric version in the second argument
  have hlin_r : ∀ (row : Vec n) (x : Vec k),
      (∀ t : Fin k, finXor n (fun j => row j && v j t) = false) →
      finXor n (fun j => row j && ω x (v j)) = false := by
    intro row x hrow
    -- Apply hlin_l to the transposed form ω'(a, b) = ω(b, a)
    have hexpand : ∀ y : Vec k, ω x y = finXor k (fun t => y t && ω x (vecBasis t)) := by
      intro y
      suffices h : ∀ s : Nat, s ≤ k →
          ω x (fun t : Fin k => if t.val < s then y t else false) =
          finXor k (fun t : Fin k => if t.val < s then y t && ω x (vecBasis t) else false) by
        have hk := h k (Nat.le_refl k)
        have h1 : (fun t : Fin k => if t.val < k then y t else false) = y := by
          funext t; simp [t.isLt]
        have h2 : (fun t : Fin k => if t.val < k then y t && ω x (vecBasis t) else false) =
            (fun t : Fin k => y t && ω x (vecBasis t)) := by
          funext t; simp [t.isLt]
        rw [h1, h2] at hk
        exact hk
      intro s
      induction s with
      | zero =>
        intro _
        have h0 : (fun t : Fin k => if t.val < 0 then y t else false) = vecZero k := by
          funext t; simp [vecZero]
        have h0' : (fun t : Fin k => if t.val < 0 then y t && ω x (vecBasis t) else false) =
            (fun _ => false) := by
          funext t; simp
        rw [h0, h0', hω_zero_r, finXor_false]
      | succ s ih =>
        intro hs
        have hsplit : (fun t : Fin k => if t.val < s + 1 then y t else false) =
            vecXor (fun t : Fin k => if t.val < s then y t else false)
                   (if y ⟨s, hs⟩ then vecBasis ⟨s, hs⟩ else vecZero k) := by
          funext t
          unfold vecXor vecBasis vecZero
          by_cases hlt : t.val < s
          · have hlt1 : t.val < s + 1 := by omega
            have hne : t ≠ ⟨s, hs⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            cases hy : y ⟨s, hs⟩ <;> simp [hlt, hlt1, hne]
          · by_cases heq : t.val = s
            · have ht : t = ⟨s, hs⟩ := Fin.ext heq
              have hlt1 : t.val < s + 1 := by omega
              subst ht
              cases hy : y ⟨s, hs⟩ <;> simp [hlt, hlt1]
            · have hlt1 : ¬(t.val < s + 1) := by omega
              have hne : t ≠ ⟨s, hs⟩ := fun h => heq (congrArg Fin.val h)
              cases hy : y ⟨s, hs⟩ <;> simp [hlt, hlt1, hne]
        rw [hsplit, hω_xor_r, ih (by omega)]
        have hsingle_ω : ω x (if y ⟨s, hs⟩ then vecBasis ⟨s, hs⟩ else vecZero k) =
            (y ⟨s, hs⟩ && ω x (vecBasis ⟨s, hs⟩)) := by
          cases y ⟨s, hs⟩
          · simp [hω_zero_r]
          · simp
        rw [hsingle_ω]
        have hxor_rhs : (fun t : Fin k => if t.val < s + 1 then y t && ω x (vecBasis t) else false) =
            (fun t : Fin k => Bool.xor
              (if t.val < s then y t && ω x (vecBasis t) else false)
              (if t = ⟨s, hs⟩ then y ⟨s, hs⟩ && ω x (vecBasis ⟨s, hs⟩) else false)) := by
          funext t
          by_cases hlt : t.val < s
          · have hlt1 : t.val < s + 1 := by omega
            have hne : t ≠ ⟨s, hs⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [hlt, hlt1, hne]
          · by_cases heq : t.val = s
            · have ht : t = ⟨s, hs⟩ := Fin.ext heq
              subst ht; simp
            · have hlt1 : ¬(t.val < s + 1) := by omega
              have hne : t ≠ ⟨s, hs⟩ := fun h => heq (congrArg Fin.val h)
              simp [hlt, hlt1, hne]
        rw [hxor_rhs, finXor_xor, finXor_single]
    have hrewrite : (fun j : Fin n => row j && ω x (v j)) =
        (fun j : Fin n => finXor k (fun t : Fin k => (row j && v j t) && ω x (vecBasis t))) := by
      funext j
      rw [hexpand (v j)]
      cases row j
      · simp [finXor_false]
      · simp
    rw [hrewrite, finXor_comm]
    have hzero : ∀ t : Fin k, finXor n (fun j => (row j && v j t) && ω x (vecBasis t)) = false := by
      intro t
      cases ω x (vecBasis t)
      · simp [finXor_false]
      · simp [hrow t]
    rw [finXor_congr hzero, finXor_false]
  -- Now either all ω(v_i, v_j) = false, or there exists (i0, j0) with ω(v_i0, v_j0) = true
  by_cases hall : ∀ i j : Fin n, ω (v i) (v j) = false
  · exact Or.inl hall
  · right
    have hex : ∃ i0 j0 : Fin n, ω (v i0) (v j0) = true := by
      apply Classical.byContradiction
      intro hno
      apply hall
      intro i j
      cases hv : ω (v i) (v j)
      · rfl
      · exfalso; exact hno ⟨i, j, hv⟩
    obtain ⟨i0, j0, h0⟩ := hex
    -- Vector b_j = ω(v i0, v j) is a nonzero codeword in Ker(A)
    let b : Vec n := fun j => ω (v i0) (v j)
    have hb_code : inCode A b := fun r => hlin_r (A r) (v i0) (hlin r)
    have hb_nz : b ≠ vecZero n := by
      intro heq
      have := congrFun heq j0
      simp [b, vecZero, h0] at this
    have hb_wt : d ≤ finCount n b := hdist b hb_code hb_nz
    -- For every j with b j = true, c^(j)_i = ω(v i, v j) is a nonzero codeword in Ker(A)
    have hcol : ∀ j : Fin n,
        (if b j then d else 0) ≤ finCount n (fun i => ω (v i) (v j)) := by
      intro j
      by_cases hbj : b j = true
      · simp only [hbj, ↓reduceIte]
        let cj : Vec n := fun i => ω (v i) (v j)
        have hcj_code : inCode A cj := fun r => hlin_l (A r) (v j) (hlin r)
        have hcj_nz : cj ≠ vecZero n := by
          intro heq
          have := congrFun heq i0
          simp [cj, vecZero] at this
          simp [b] at hbj
          rw [hbj] at this
          contradiction
        exact hdist cj hcj_code hcj_nz
      · simp [hbj]
    have hsum := finSum_le hcol
    have hlhs : finSum n (fun j => if b j then d else 0) = d * finCount n b := by
      unfold finCount
      rw [← finSum_mul_left]
      apply finSum_congr; intro j
      cases b j <;> simp
    rw [hlhs] at hsum
    exact Nat.le_trans (Nat.mul_le_mul_left d hb_wt) hsum

/-! ## Section 5: Theorem A — Exact Orbit-Dual Syndrome Identity & Strict Stability Transfer -/

/-- Linear evaluation map `evalW B : Vec k → Vec n` sending `u ↦ ∑_t u_t B_t`. -/
def evalW {k n : Nat} (B : Fin k → Vec n) (u : Vec k) : Vec n :=
  fun j => innerProd u (fun t => B t j)

theorem evalW_zero {k n : Nat} (B : Fin k → Vec n) :
    evalW B (vecZero k) = vecZero n := by
  funext j; exact innerProd_zero_left _

theorem evalW_xor {k n : Nat} (B : Fin k → Vec n) (u v : Vec k) :
    evalW B (vecXor u v) = vecXor (evalW B u) (evalW B v) := by
  funext j; exact innerProd_xor_left u v _

theorem evalW_basis {k n : Nat} (B : Fin k → Vec n) (t : Fin k) :
    evalW B (vecBasis t) = B t := by
  funext j; exact innerProd_basis_left t _

theorem innerProd_evalW {k n : Nat} (B : Fin k → Vec n) (a : Vec n) (u : Vec k) :
    innerProd a (evalW B u) = innerProd (fun t => innerProd a (B t)) u := by
  simp only [innerProd, evalW]
  have h1 : (fun j : Fin n => a j && finXor k (fun t => u t && B t j)) =
      (fun j : Fin n => finXor k (fun t => (a j && B t j) && u t)) := by
    funext j
    cases a j
    · simp [finXor_false]
    · simp only [Bool.true_and]
      apply finXor_congr; intro t; exact Bool.and_comm _ _
  have h2 : (fun t : Fin k => finXor n (fun j => a j && B t j) && u t) =
      (fun t : Fin k => finXor n (fun j => (a j && B t j) && u t)) := by
    funext t
    cases u t
    · simp [finXor_false]
    · simp
  rw [h1, h2]
  exact finXor_comm _

/-- Canonical translation action of `F_2^n` on `Vec k ≃ Fin (2^k)` induced by `B : Fin k → Vec n`:
    generator `x_j` acts by XOR with column `j` (`fun t => B t j`). -/
def orbitAction {k n : Nat} (B : Fin k → Vec n) (j : Fin n) : Perm (2 ^ k) where
  toFun := fun x => vecToFin (vecXor (finToVec x) (fun t => B t j))
  invFun := fun x => vecToFin (vecXor (finToVec x) (fun t => B t j))
  left_inv := fun x => by
    simp [finToVec_vecToFin, vecXor_assoc, vecXor_self, vecXor_zero_right, vecToFin_finToVec]
  right_inv := fun x => by
    simp [finToVec_vecToFin, vecXor_assoc, vecXor_self, vecXor_zero_right, vecToFin_finToVec]

theorem orbitAction_order_two {k n : Nat} (B : Fin k → Vec n) (j : Fin n) :
    Perm.comp (orbitAction B j) (orbitAction B j) = Perm.id (2 ^ k) := by
  apply Perm.ext; intro x
  simp [Perm.comp, Perm.id, orbitAction, finToVec_vecToFin, vecXor_assoc, vecXor_self,
    vecXor_zero_right, vecToFin_finToVec]

theorem orbitAction_comm {k n : Nat} (B : Fin k → Vec n) (i j : Fin n) :
    Perm.comp (orbitAction B i) (orbitAction B j) =
    Perm.comp (orbitAction B j) (orbitAction B i) := by
  apply Perm.ext; intro x
  simp only [Perm.comp, orbitAction, finToVec_vecToFin]
  apply congrArg vecToFin
  rw [vecXor_assoc, vecXor_comm (fun t => B t j), ← vecXor_assoc]

theorem evalWord_orbitAction : {k n : Nat} → (B : Fin k → Vec n) → (w : Vec n) →
    (x : Fin (2 ^ k)) →
    (evalWord (orbitAction B) w).toFun x =
    vecToFin (vecXor (finToVec x) (fun t => innerProd w (B t)))
  | k, 0, B, w, x => by
    simp only [evalWord, Perm.id]
    have hz : (fun t : Fin k => innerProd w (B t)) = vecZero k := by
      funext t; rfl
    rw [hz, vecXor_zero_right, vecToFin_finToVec]
  | k, n + 1, B, w, x => by
    simp only [evalWord, Perm.comp]
    have ih := evalWord_orbitAction (fun t : Fin k => fun j : Fin n => B t j.castSucc)
      (fun j : Fin n => w j.castSucc)
    have hfun : (fun j : Fin n => orbitAction B j.castSucc) =
        orbitAction (fun t : Fin k => fun j : Fin n => B t j.castSucc) := rfl
    rw [hfun]
    cases hw : w (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Perm.id]
      rw [ih x]
      apply congrArg vecToFin
      congr 1; funext t
      simp only [innerProd, finXor, hw, Bool.false_and, Bool.xor_false]
    · simp only [↓reduceIte]
      rw [ih ((orbitAction B (Fin.last n)).toFun x)]
      simp only [orbitAction, finToVec_vecToFin]
      apply congrArg vecToFin
      rw [vecXor_assoc]
      congr 1; funext t
      simp only [vecXor, innerProd, finXor, hw, Bool.true_and, Bool.xor_comm]

/-- For any translation `x ↦ x ⊕ s` on `Fin (2^k)`, its Hamming distance numerator from `Id`
    equals `2 * #{x : ⟨s, x⟩ = 1}`. -/
theorem translation_dhNum_eq_two_count {k : Nat} (s : Vec k) :
    dhNum
      { toFun := fun x => vecToFin (vecXor (finToVec x) s)
        invFun := fun x => vecToFin (vecXor (finToVec x) s)
        left_inv := fun x => by
          simp [finToVec_vecToFin, vecXor_assoc, vecXor_self, vecXor_zero_right, vecToFin_finToVec]
        right_inv := fun x => by
          simp [finToVec_vecToFin, vecXor_assoc, vecXor_self, vecXor_zero_right, vecToFin_finToVec] }
      (Perm.id (2 ^ k)) (Nat.le_refl _) =
    2 * finCount (2 ^ k) (fun x => innerProd s (finToVec x)) := by
  by_cases hs : s = vecZero k
  · subst hs
    rw [innerProd_count_zero, Nat.mul_zero]
    have hid : ({ toFun := fun x => vecToFin (vecXor (finToVec x) (vecZero k))
                  invFun := fun x => vecToFin (vecXor (finToVec x) (vecZero k))
                  left_inv := fun x => by
                    simp [vecXor_zero_right, vecToFin_finToVec]
                  right_inv := fun x => by
                    simp [vecXor_zero_right, vecToFin_finToVec] } : Perm (2 ^ k)) =
        Perm.id (2 ^ k) := by
      apply Perm.ext; intro x; simp [Perm.id, vecXor_zero_right, vecToFin_finToVec]
    rw [hid]
    exact dhNum_self_id
  · rw [innerProd_count_half s hs]
    apply dhNum_fpf_id
    intro x heq
    have hvec := congrArg finToVec heq
    rw [finToVec_vecToFin] at hvec
    apply hs
    funext t
    have ht := congrFun hvec t
    simp only [vecXor] at ht
    cases hx : finToVec x t <;> cases hst : s t <;> simp [hx, hst] at ht <;> rfl

/-- Theorem A1 (Exact Orbit-Dual Syndrome Identity):
    For EVERY `A ∈ M_{m × n}(F_2)` and EVERY orbit action `orbitAction B` on `Fin (2^k)`:
    `∑_{i : Fin m} dhNum (evalWord (orbitAction B) (A i)) Id = 2 * ∑_{x : Fin (2^k)} syndromeWeight A (evalW B (finToVec x))`. -/
theorem orbit_syndrome_identity {m n k : Nat} (A : MatrixF2 m n) (B : Fin k → Vec n) :
    finSum m (fun i => dhNum (evalWord (orbitAction B) (A i)) (Perm.id (2 ^ k)) (Nat.le_refl _)) =
    2 * finSum (2 ^ k) (fun x => syndromeWeight A (evalW B (finToVec x))) := by
  have hrow : ∀ i : Fin m,
      dhNum (evalWord (orbitAction B) (A i)) (Perm.id (2 ^ k)) (Nat.le_refl _) =
      2 * finCount (2 ^ k) (fun x => innerProd (A i) (evalW B (finToVec x))) := by
    intro i
    let s : Vec k := fun t => innerProd (A i) (B t)
    have hperm : evalWord (orbitAction B) (A i) =
        { toFun := fun x => vecToFin (vecXor (finToVec x) s)
          invFun := fun x => vecToFin (vecXor (finToVec x) s)
          left_inv := fun x => by
            simp [finToVec_vecToFin, vecXor_assoc, vecXor_self, vecXor_zero_right, vecToFin_finToVec]
          right_inv := fun x => by
            simp [finToVec_vecToFin, vecXor_assoc, vecXor_self, vecXor_zero_right, vecToFin_finToVec] } := by
      apply Perm.ext; intro x; exact evalWord_orbitAction B (A i) x
    rw [hperm, translation_dhNum_eq_two_count s]
    congr 1
    apply finCount_congr; intro x
    exact (innerProd_evalW B (A i) (finToVec x)).symm
  rw [finSum_congr hrow, finSum_mul_left]
  congr 1
  unfold syndromeWeight finCount
  exact finSum_comm _

/-- Exact Distance Identity between two orbit actions `orbitAction B` and `orbitAction B'`
    on the same `Fin (2^k)`:
    `∑_j dhNum (orbitAction B j) (orbitAction B' j) = 2 * ∑_x vecDist (evalW B x) (evalW B' x)`. -/
theorem orbitAction_dist_identity {k n : Nat} (B B' : Fin k → Vec n) :
    finSum n (fun j => dhNum (orbitAction B j) (orbitAction B' j) (Nat.le_refl _)) =
    2 * finSum (2 ^ k) (fun x => vecDist (evalW B (finToVec x)) (evalW B' (finToVec x))) := by
  have hcol : ∀ j : Fin n,
      dhNum (orbitAction B j) (orbitAction B' j) (Nat.le_refl _) =
      2 * finCount (2 ^ k) (fun x => Bool.xor (evalW B (finToVec x) j) (evalW B' (finToVec x) j)) := by
    intro j
    let s : Vec k := vecXor (fun t => B t j) (fun t => B' t j)
    have hdh : dhNum (orbitAction B j) (orbitAction B' j) (Nat.le_refl _) =
        dhNum
          { toFun := fun x => vecToFin (vecXor (finToVec x) s)
            invFun := fun x => vecToFin (vecXor (finToVec x) s)
            left_inv := fun x => by
              simp [finToVec_vecToFin, vecXor_assoc, vecXor_self, vecXor_zero_right, vecToFin_finToVec]
            right_inv := fun x => by
              simp [finToVec_vecToFin, vecXor_assoc, vecXor_self, vecXor_zero_right, vecToFin_finToVec] }
          (Perm.id (2 ^ k)) (Nat.le_refl _) := by
      rw [dhNum_same, dhNum_same]
      apply finCount_congr; intro x
      simp only [orbitAction, Perm.id]
      have hiff : (vecToFin (vecXor (finToVec x) (fun t => B t j))).val =
                  (vecToFin (vecXor (finToVec x) (fun t => B' t j))).val ↔
                  (vecToFin (vecXor (finToVec x) s)).val = x.val := by
        constructor
        · intro heq
          have hv := congrArg finToVec (Fin.ext heq : vecToFin _ = vecToFin _)
          rw [finToVec_vecToFin, finToVec_vecToFin] at hv
          have hs0 : s = vecZero k := by
            funext t
            have ht := congrFun hv t
            simp only [vecXor] at ht
            simp only [s, vecXor, vecZero]
            cases hx : finToVec x t <;> cases hb : B t j <;> cases hb' : B' t j <;>
              simp [hx, hb, hb'] at ht <;> rfl
          rw [hs0, vecXor_zero_right, vecToFin_finToVec]
        · intro heq
          have hv := congrArg finToVec (Fin.ext heq : vecToFin _ = x)
          rw [finToVec_vecToFin] at hv
          have hbb : (fun t => B t j) = (fun t => B' t j) := by
            funext t
            have ht := congrFun hv t
            simp only [vecXor, s] at ht
            cases hx : finToVec x t <;> cases hb : B t j <;> cases hb' : B' t j <;>
              simp [hx, hb, hb'] at ht <;> rfl
          rw [hbb]
      by_cases h1 : (vecToFin (vecXor (finToVec x) (fun t => B t j))).val =
                    (vecToFin (vecXor (finToVec x) (fun t => B' t j))).val
      · have h2 := hiff.mp h1
        simp [h1, h2]
      · have h2 : (vecToFin (vecXor (finToVec x) s)).val ≠ x.val := fun h => h1 (hiff.mpr h)
        have hb1 : ((vecToFin (vecXor (finToVec x) (fun t => B t j))).val ==
                    (vecToFin (vecXor (finToVec x) (fun t => B' t j))).val) = false :=
          beq_false_of_ne h1
        have hb2 : ((vecToFin (vecXor (finToVec x) s)).val == x.val) = false :=
          beq_false_of_ne h2
        rw [hb1, hb2]
    rw [hdh, translation_dhNum_eq_two_count s]
    congr 1
    apply finCount_congr; intro x
    simp only [evalW, s]
    rw [innerProd_comm, innerProd_xor_right, innerProd_comm]
  rw [finSum_congr hcol, finSum_mul_left]
  congr 1
  unfold vecDist vecWeight vecXor finCount
  exact finSum_comm _

/-- Decidable check for membership in `Ker(A)`. -/
def inCodeBool {m n : Nat} (A : MatrixF2 m n) (v : Vec n) : Bool :=
  decide (syndromeWeight A v = 0)

theorem inCodeBool_iff {m n : Nat} (A : MatrixF2 m n) (v : Vec n) :
    inCodeBool A v = true ↔ inCode A v := by
  unfold inCodeBool syndromeWeight inCode
  simp only [decide_eq_true_eq]
  constructor
  · intro h i
    cases hi : innerProd (A i) v
    · rfl
    · exfalso
      have hpos : 0 < finCount m (fun r => innerProd (A r) v) :=
        (finCount_pos_iff _).mpr ⟨i, hi⟩
      omega
  · intro h
    unfold finCount
    have h0 : ∀ i : Fin m, (if innerProd (A i) v then 1 else 0) = 0 := by
      intro i; rw [h i]; rfl
    rw [finSum_congr h0, finSum_zero]

theorem inCode_zero {m n : Nat} (A : MatrixF2 m n) : inCode A (vecZero n) :=
  fun i => innerProd_zero_right (A i)

theorem inCode_xor {m n : Nat} (A : MatrixF2 m n) {c1 c2 : Vec n}
    (h1 : inCode A c1) (h2 : inCode A c2) : inCode A (vecXor c1 c2) := by
  intro i
  rw [innerProd_xor_right, h1 i, h2 i]; rfl

/-- Minimum Hamming distance from `v ∈ F_2^n` to `Ker(A)`, computed over `Fin (2^n)`. -/
def minCodeDistAux {m n : Nat} (A : MatrixF2 m n) (v : Vec n) : (t : Nat) → t ≤ 2 ^ n → Nat
  | 0, _ => n
  | t + 1, ht =>
    let prev := minCodeDistAux A v t (by omega)
    let c := finToVec (⟨t, ht⟩ : Fin (2 ^ n))
    if inCodeBool A c then Nat.min prev (vecDist v c) else prev

def minCodeDist {m n : Nat} (A : MatrixF2 m n) (v : Vec n) : Nat :=
  minCodeDistAux A v (2 ^ n) (Nat.le_refl _)

theorem minCodeDistAux_le_all {m n : Nat} (A : MatrixF2 m n) (v : Vec n) :
    ∀ (t : Nat) (ht : t ≤ 2 ^ n) (x : Fin (2 ^ n)), x.val < t →
      inCode A (finToVec x) → minCodeDistAux A v t ht ≤ vecDist v (finToVec x)
  | 0, _, x, hlt, _ => by omega
  | t + 1, ht, x, hlt, hc => by
    simp only [minCodeDistAux]
    by_cases hxt : x.val < t
    · have ih := minCodeDistAux_le_all A v t (by omega) x hxt hc
      by_cases hcb : inCodeBool A (finToVec ⟨t, ht⟩) = true
      · simp only [hcb, ↓reduceIte]
        exact Nat.le_trans (Nat.min_le_left _ _) ih
      · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
        exact ih
    · have hxeq : x = ⟨t, ht⟩ := Fin.ext (by dsimp; omega)
      subst hxeq
      have hcb : inCodeBool A (finToVec ⟨t, ht⟩) = true := (inCodeBool_iff A _).mpr hc
      simp only [hcb, ↓reduceIte]
      exact Nat.min_le_right _ _

theorem vecToNat_vecZero : (k : Nat) → vecToNat (vecZero k) = 0
  | 0 => rfl
  | k + 1 => by simp only [vecToNat, vecZero, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact vecToNat_vecZero k

theorem minCodeDistAux_attained {m n : Nat} (A : MatrixF2 m n) (v : Vec n) :
    ∀ (t : Nat) (ht : t ≤ 2 ^ n), 0 < t →
      ∃ c : Vec n, inCode A c ∧ vecDist v c = minCodeDistAux A v t ht
  | 0, _, hpos => by omega
  | 1, ht, _ => by
    simp only [minCodeDistAux]
    have hz : finToVec (⟨0, ht⟩ : Fin (2 ^ n)) = vecZero n := by
      have : (⟨0, ht⟩ : Fin (2 ^ n)) = vecToFin (vecZero n) := by
        apply Fin.ext
        exact (vecToNat_vecZero n).symm
      rw [this, finToVec_vecToFin]
    have hcb : inCodeBool A (finToVec ⟨0, ht⟩) = true := by
      rw [hz]; exact (inCodeBool_iff A _).mpr (inCode_zero A)
    simp only [hcb, ↓reduceIte]
    have hle : vecDist v (finToVec ⟨0, ht⟩) ≤ n := finCount_le n _
    refine ⟨vecZero n, inCode_zero A, ?_⟩
    rw [← hz]
    exact (Nat.min_eq_right hle).symm
  | t + 2, ht, _ => by
    have hdef : minCodeDistAux A v (t + 2) ht =
        if inCodeBool A (finToVec ⟨t + 1, ht⟩) then
          Nat.min (minCodeDistAux A v (t + 1) (by omega)) (vecDist v (finToVec ⟨t + 1, ht⟩))
        else minCodeDistAux A v (t + 1) (by omega) := rfl
    rw [hdef]
    have ih := minCodeDistAux_attained A v (t + 1) (by omega) (by omega)
    by_cases hcb : inCodeBool A (finToVec ⟨t + 1, ht⟩) = true
    · simp only [hcb, ↓reduceIte]
      have hmindef : (minCodeDistAux A v (t + 1) (by omega)).min (vecDist v (finToVec ⟨t + 1, ht⟩)) =
          if minCodeDistAux A v (t + 1) (by omega) ≤ vecDist v (finToVec ⟨t + 1, ht⟩) then
            minCodeDistAux A v (t + 1) (by omega)
          else vecDist v (finToVec ⟨t + 1, ht⟩) := rfl
      rw [hmindef]
      by_cases hcmp : minCodeDistAux A v (t + 1) (by omega) ≤ vecDist v (finToVec ⟨t + 1, ht⟩)
      · simp only [hcmp, ↓reduceIte]; exact ih
      · simp only [hcmp, ↓reduceIte]
        exact ⟨finToVec ⟨t + 1, ht⟩, (inCodeBool_iff A _).mp hcb, rfl⟩
    · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem minCodeDist_le {m n : Nat} (A : MatrixF2 m n) (v c : Vec n) (hc : inCode A c) :
    minCodeDist A v ≤ vecDist v c := by
  have h := minCodeDistAux_le_all A v (2 ^ n) (Nat.le_refl _) (vecToFin c) (vecToFin c).isLt
    (by rw [finToVec_vecToFin]; exact hc)
  rw [finToVec_vecToFin] at h
  exact h

theorem minCodeDist_attained {m n : Nat} (A : MatrixF2 m n) (v : Vec n) :
    ∃ c : Vec n, inCode A c ∧ vecDist v c = minCodeDist A v :=
  minCodeDistAux_attained A v (2 ^ n) (Nat.le_refl _) (Nat.two_pow_pos n)

theorem minCodeDist_triangle {m n : Nat} (A : MatrixF2 m n) (u v : Vec n) :
    minCodeDist A (vecXor u v) ≤ minCodeDist A u + minCodeDist A v := by
  obtain ⟨cu, hcu, hdu⟩ := minCodeDist_attained A u
  obtain ⟨cv, hcv, hdv⟩ := minCodeDist_attained A v
  have hsum_code : inCode A (vecXor cu cv) := inCode_xor A hcu hcv
  have hle := minCodeDist_le A (vecXor u v) (vecXor cu cv) hsum_code
  have htri : vecDist (vecXor u v) (vecXor cu cv) ≤ vecDist u cu + vecDist v cv := by
    have heq : vecXor (vecXor u v) (vecXor cu cv) = vecXor (vecXor u cu) (vecXor v cv) := by
      funext i; simp only [vecXor]
      cases u i <;> cases v i <;> cases cu i <;> cases cv i <;> rfl
    unfold vecDist
    rw [heq]
    have htri' := vecDist_triangle (vecXor u cu) (vecZero n) (vecXor v cv)
    unfold vecDist at htri'
    rw [vecXor_zero_right, vecXor_zero_left] at htri'
    exact htri'
  omega

/-- Small-Defect Exact Linear Rounding Lemma:
    If `12 * etaSum < d * 2^k` (where `etaSum = ∑_x minCodeDist A (evalW B x)`),
    then there exists `B' : Fin k → Vec n` whose `orbitAction B'` is an EXACT
    code homomorphism (`IsCodeHom A (orbitAction B')`) at EXACT Hamming distance
    `2 * etaSum` from `orbitAction B`. -/
theorem small_defect_exact_rounding {m n k d : Nat}
    (A : MatrixF2 m n) (hdist : HasMinDist A d) (B : Fin k → Vec n)
    (hsmall : 12 * finSum (2 ^ k) (fun x => minCodeDist A (evalW B (finToVec x))) < d * 2 ^ k) :
    ∃ B' : Fin k → Vec n,
      IsCodeHom A (orbitAction B') ∧
      finSum n (fun j => dhNum (orbitAction B j) (orbitAction B' j) (Nat.le_refl _)) =
      2 * finSum (2 ^ k) (fun x => minCodeDist A (evalW B (finToVec x))) := by
  let N := 2 ^ k
  have hNpos : 0 < N := Nat.two_pow_pos k
  let etaSum := finSum N (fun x => minCodeDist A (evalW B (finToVec x)))
  -- Step 1: Markov's inequality on G = {x | N * minCodeDist(evalW B x) ≤ 2 * etaSum}
  let good : Fin N → Bool := fun x =>
    decide (N * minCodeDist A (evalW B (finToVec x)) ≤ 2 * etaSum)
  have hbad_bound : finCount N (fun x => !good x) * (2 * etaSum + 1) ≤ N * etaSum := by
    have hpt : ∀ x : Fin N,
        (if !good x then 2 * etaSum + 1 else 0) ≤ N * minCodeDist A (evalW B (finToVec x)) := by
      intro x
      by_cases hg : good x = true
      · simp [hg]
      · simp only [hg, Bool.not_false, ↓reduceIte]
        have hgt : ¬(N * minCodeDist A (evalW B (finToVec x)) ≤ 2 * etaSum) := by
          intro hle; apply hg; exact decide_eq_true hle
        omega
    have hsum := finSum_le hpt
    rw [finSum_mul_left] at hsum
    have hlhs : finSum N (fun x => if !good x then 2 * etaSum + 1 else 0) =
        finCount N (fun x => !good x) * (2 * etaSum + 1) := by
      unfold finCount
      rw [← finSum_mul_right]
      apply finSum_congr; intro x; cases hg : good x <;> simp [hg]
    rw [hlhs] at hsum
    exact hsum
  have hgood_half : N < 2 * finCount N good := by
    have hcompl := finCount_compl N good
    by_cases hbad0 : finCount N (fun x => !good x) = 0
    · omega
    · have hlt : 2 * finCount N (fun x => !good x) < N := by
        apply Classical.byContradiction
        intro hge
        have hle : N ≤ 2 * finCount N (fun x => !good x) := by omega
        have hmul : N * etaSum ≤ (2 * finCount N (fun x => !good x)) * etaSum :=
          Nat.mul_le_mul_right etaSum hle
        have h1 : (2 * finCount N (fun x => !good x)) * etaSum + finCount N (fun x => !good x) =
            finCount N (fun x => !good x) * (2 * etaSum + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (finCount N (fun x => !good x)) (2 * etaSum),
              Nat.mul_assoc, Nat.mul_comm (finCount N (fun x => !good x)) etaSum, ← Nat.mul_assoc]
        omega
      omega
  -- Step 2: Pigeonhole: every u ∈ Vec k is g1 ⊕ g2 with g1, g2 ∈ G, so N * minCodeDist ≤ 4 * etaSum
  have hall_close : ∀ u : Vec k, 3 * minCodeDist A (evalW B u) < d := by
    intro u
    let shift : Fin N → Fin N := fun y => vecToFin (vecXor u (finToVec y))
    have hshift_inv : ∀ y, shift (shift y) = y := by
      intro y
      simp only [shift, finToVec_vecToFin, ← vecXor_assoc, vecXor_self, vecXor_zero_left,
        vecToFin_finToVec]
    have hshift_cnt : finCount N (fun y => good (shift y)) = finCount N good :=
      finCount_bijection shift shift hshift_inv hshift_inv good
    -- Since finCount good + finCount (good ∘ shift) > N, there exists y with both true
    have hex_y : ∃ y : Fin N, good y = true ∧ good (shift y) = true := by
      apply Classical.byContradiction
      intro hno
      have hdisj : ∀ y : Fin N, (if good y then 1 else 0) + (if good (shift y) then 1 else 0) ≤ 1 := by
        intro y
        cases h1 : good y <;> cases h2 : good (shift y)
        · decide
        · decide
        · decide
        · exfalso; exact hno ⟨y, h1, h2⟩
      have hsum := finSum_le hdisj
      rw [finSum_add, finSum_const, Nat.mul_one] at hsum
      change finCount N good + finCount N (fun y => good (shift y)) ≤ N at hsum
      rw [hshift_cnt] at hsum
      omega
    obtain ⟨y, hy1, hy2⟩ := hex_y
    have hle1 : N * minCodeDist A (evalW B (finToVec y)) ≤ 2 * etaSum := of_decide_eq_true hy1
    have hle2 : N * minCodeDist A (evalW B (finToVec (shift y))) ≤ 2 * etaSum := of_decide_eq_true hy2
    have hu_eq : u = vecXor (finToVec y) (finToVec (shift y)) := by
      simp only [shift, finToVec_vecToFin]
      rw [vecXor_comm u (finToVec y), ← vecXor_assoc, vecXor_self, vecXor_zero_left]
    have htri : minCodeDist A (evalW B u) ≤
        minCodeDist A (evalW B (finToVec y)) + minCodeDist A (evalW B (finToVec (shift y))) := by
      rw [hu_eq, evalW_xor]
      exact minCodeDist_triangle A _ _
    have h4 : N * minCodeDist A (evalW B u) ≤ 4 * etaSum := by
      calc N * minCodeDist A (evalW B u)
          ≤ N * (minCodeDist A (evalW B (finToVec y)) + minCodeDist A (evalW B (finToVec (shift y)))) :=
            Nat.mul_le_mul_left N htri
        _ = N * minCodeDist A (evalW B (finToVec y)) + N * minCodeDist A (evalW B (finToVec (shift y))) :=
            Nat.mul_add _ _ _
        _ ≤ 2 * etaSum + 2 * etaSum := Nat.add_le_add hle1 hle2
        _ = 4 * etaSum := by omega
    -- 3 * N * minCodeDist ≤ 12 * etaSum < d * N, cancel N > 0
    have h3N : (3 * minCodeDist A (evalW B u)) * N < d * N := by
      calc (3 * minCodeDist A (evalW B u)) * N
          = 3 * (N * minCodeDist A (evalW B u)) := by
            rw [Nat.mul_assoc, Nat.mul_comm (minCodeDist A (evalW B u)) N]
        _ ≤ 3 * (4 * etaSum) := Nat.mul_le_mul_left 3 h4
        _ = 12 * etaSum := by omega
        _ < d * N := hsmall
    exact Nat.lt_of_mul_lt_mul_right h3N
  -- Step 3: Define nearest codeword map Φ : Vec k → Vec n and prove it is EXACTLY linear
  let Φ : Vec k → Vec n := fun u => Classical.choose (minCodeDist_attained A (evalW B u))
  have hΦ_code : ∀ u : Vec k, inCode A (Φ u) :=
    fun u => (Classical.choose_spec (minCodeDist_attained A (evalW B u))).1
  have hΦ_dist : ∀ u : Vec k, vecDist (evalW B u) (Φ u) = minCodeDist A (evalW B u) :=
    fun u => (Classical.choose_spec (minCodeDist_attained A (evalW B u))).2
  have hΦ_zero : Φ (vecZero k) = vecZero n := by
    have h0 := hΦ_dist (vecZero k)
    rw [evalW_zero] at h0
    have hle : minCodeDist A (vecZero n) ≤ 0 := by
      have := minCodeDist_le A (vecZero n) (vecZero n) (inCode_zero A)
      rw [vecDist_self] at this; exact this
    have hw : vecWeight (Φ (vecZero k)) = 0 := by
      unfold vecDist at h0
      rw [vecXor_zero_left] at h0
      omega
    exact (vecWeight_zero_iff _).mp hw
  have hΦ_lin : ∀ u1 u2 : Vec k, Φ (vecXor u1 u2) = vecXor (Φ u1) (Φ u2) := by
    intro u1 u2
    have hdiff_code : inCode A (vecXor (Φ (vecXor u1 u2)) (vecXor (Φ u1) (Φ u2))) :=
      inCode_xor A (hΦ_code _) (inCode_xor A (hΦ_code u1) (hΦ_code u2))
    have hdiff_lt : vecWeight (vecXor (Φ (vecXor u1 u2)) (vecXor (Φ u1) (Φ u2))) < d := by
      have h1 : vecDist (Φ (vecXor u1 u2)) (evalW B (vecXor u1 u2)) = minCodeDist A (evalW B (vecXor u1 u2)) := by
        rw [vecDist_comm]; exact hΦ_dist _
      have h2 : vecDist (evalW B (vecXor u1 u2)) (vecXor (Φ u1) (Φ u2)) ≤
          vecDist (evalW B u1) (Φ u1) + vecDist (evalW B u2) (Φ u2) := by
        rw [evalW_xor]
        have heq : vecXor (vecXor (evalW B u1) (evalW B u2)) (vecXor (Φ u1) (Φ u2)) =
            vecXor (vecXor (evalW B u1) (Φ u1)) (vecXor (evalW B u2) (Φ u2)) := by
          funext i; simp only [vecXor]
          cases evalW B u1 i <;> cases evalW B u2 i <;> cases Φ u1 i <;> cases Φ u2 i <;> rfl
        unfold vecDist
        rw [heq]
        have htri' := vecDist_triangle (vecXor (evalW B u1) (Φ u1)) (vecZero n) (vecXor (evalW B u2) (Φ u2))
        unfold vecDist at htri'
        rw [vecXor_zero_right, vecXor_zero_left] at htri'
        exact htri'
      have htri := vecDist_triangle (Φ (vecXor u1 u2)) (evalW B (vecXor u1 u2)) (vecXor (Φ u1) (Φ u2))
      have hc1 := hall_close (vecXor u1 u2)
      have hc2 := hall_close u1
      have hc3 := hall_close u2
      rw [hΦ_dist u1, hΦ_dist u2] at h2
      unfold vecDist at h1 h2 htri
      omega
    have hdiff_zero : vecXor (Φ (vecXor u1 u2)) (vecXor (Φ u1) (Φ u2)) = vecZero n := by
      apply Classical.byContradiction
      intro hne
      have hge := hdist _ hdiff_code hne
      omega
    funext i
    have hi : Bool.xor (Φ (vecXor u1 u2) i) (vecXor (Φ u1) (Φ u2) i) = false :=
      congrFun hdiff_zero i
    cases h1 : Φ (vecXor u1 u2) i <;> cases h2 : vecXor (Φ u1) (Φ u2) i <;>
      simp [h1, h2] at hi <;> rfl
  -- Step 4: Set B' t := Φ (vecBasis t) and verify evalW B' u = Φ u for all u : Vec k
  let B' : Fin k → Vec n := fun t => Φ (vecBasis t)
  have hevalB' : ∀ u : Vec k, evalW B' u = Φ u := by
    intro u
    suffices h : ∀ s : Nat, s ≤ k →
        evalW B' (fun t : Fin k => if t.val < s then u t else false) =
        Φ (fun t : Fin k => if t.val < s then u t else false) by
      have hk := h k (Nat.le_refl k)
      have hu : (fun t : Fin k => if t.val < k then u t else false) = u := by
        funext t; simp [t.isLt]
      rw [hu] at hk
      exact hk
    intro s
    induction s with
    | zero =>
      intro _
      have h0 : (fun t : Fin k => if t.val < 0 then u t else false) = vecZero k := by
        funext t; simp [vecZero]
      rw [h0, evalW_zero, hΦ_zero]
    | succ s ih =>
      intro hs
      have hsplit : (fun t : Fin k => if t.val < s + 1 then u t else false) =
          vecXor (fun t : Fin k => if t.val < s then u t else false)
                 (if u ⟨s, hs⟩ then vecBasis ⟨s, hs⟩ else vecZero k) := by
        funext t
        unfold vecXor vecBasis vecZero
        by_cases hlt : t.val < s
        · have hlt1 : t.val < s + 1 := by omega
          have hne : t ≠ ⟨s, hs⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
          cases hu : u ⟨s, hs⟩ <;> simp [hlt, hlt1, hne]
        · by_cases heq : t.val = s
          · have ht : t = ⟨s, hs⟩ := Fin.ext heq
            have hlt1 : t.val < s + 1 := by omega
            subst ht
            cases hu : u ⟨s, hs⟩ <;> simp [hlt, hlt1]
          · have hlt1 : ¬(t.val < s + 1) := by omega
            have hne : t ≠ ⟨s, hs⟩ := fun h => heq (congrArg Fin.val h)
            cases hu : u ⟨s, hs⟩ <;> simp [hlt, hlt1, hne]
      rw [hsplit, evalW_xor, hΦ_lin, ih (by omega)]
      congr 1
      cases u ⟨s, hs⟩
      · simp [evalW_zero, hΦ_zero]
      · simp [evalW_basis, B']
  -- Step 5: Verify IsCodeHom A (orbitAction B') and exact distance identity
  refine ⟨B', ?_, ?_⟩
  · refine ⟨orbitAction_order_two B', orbitAction_comm B', ?_⟩
    intro i
    apply Perm.ext; intro x
    rw [evalWord_orbitAction B' (A i) x]
    have hzero : (fun t : Fin k => innerProd (A i) (B' t)) = vecZero k := by
      funext t
      exact hΦ_code (vecBasis t) i
    rw [hzero, vecXor_zero_right, vecToFin_finToVec]
    rfl
  · rw [orbitAction_dist_identity B B']
    congr 1
    apply finSum_congr; intro x
    rw [hevalB' (finToVec x), hΦ_dist (finToVec x)]

/-- Theorem A2 (Strict Degree-Preserving Stability Transfer for Locally Testable Codes):
    For EVERY binary linear code `A ∈ M_{m × n}(F_2)` with minimum distance `d` (`d ≤ n`)
    and `(p / q)`-local testability, and EVERY orbit action `orbitAction B` on `Fin (2^k)`,
    there exists an EXACT code homomorphism `φ : Fin n → Perm (2^k)` (`IsCodeHom A φ`) with:
    `p * m * d * ∑_j dhNum (orbitAction B j) (φ j) ≤ 6 * q * n^2 * ∑_i dhNum (evalWord (orbitAction B) (A i)) Id`.
    In normalized form: `d_h(ψ, φ) ≤ (6 / (κ * δ)) * eps_lin(ψ)` with ZERO degree enlargement. -/
theorem ltc_strict_permutation_stability {m n k d p q : Nat}
    (A : MatrixF2 m n) (hdist : HasMinDist A d) (hdle : d ≤ n)
    (hltc : IsLocallyTestable A p q) (B : Fin k → Vec n) :
    ∃ φ : Fin n → Perm (2 ^ k),
      IsCodeHom A φ ∧
      p * m * d * finSum n (fun j => dhNum (orbitAction B j) (φ j) (Nat.le_refl _)) ≤
      6 * q * n * n * finSum m (fun i => dhNum (evalWord (orbitAction B) (A i)) (Perm.id (2 ^ k)) (Nat.le_refl _)) := by
  let N := 2 ^ k
  let etaSum := finSum N (fun x => minCodeDist A (evalW B (finToVec x)))
  let synSum := finSum N (fun x => syndromeWeight A (evalW B (finToVec x)))
  -- First establish: p * m * etaSum ≤ q * n * synSum from IsLocallyTestable A p q
  have hltc_sum : p * m * etaSum ≤ q * n * synSum := by
    have hpt : ∀ x : Fin N,
        p * m * minCodeDist A (evalW B (finToVec x)) ≤
        q * n * syndromeWeight A (evalW B (finToVec x)) := by
      intro x
      obtain ⟨c, hc, hbound⟩ := hltc (evalW B (finToVec x))
      have hmin := minCodeDist_le A (evalW B (finToVec x)) c hc
      exact Nat.le_trans (Nat.mul_le_mul_left (p * m) hmin) hbound
    have hsum := finSum_le hpt
    rw [finSum_mul_left, finSum_mul_left] at hsum
    exact hsum
  -- Second, use Theorem A1 (orbit_syndrome_identity): epsLinSum = 2 * synSum
  have heps : finSum m (fun i => dhNum (evalWord (orbitAction B) (A i)) (Perm.id N) (Nat.le_refl _)) =
      2 * synSum := orbit_syndrome_identity A B
  rw [heps]
  -- Case split on small defect vs large defect
  by_cases hsmall : 12 * etaSum < d * N
  · obtain ⟨B', hhom, hdist_eq⟩ := small_defect_exact_rounding A hdist B hsmall
    refine ⟨orbitAction B', hhom, ?_⟩
    rw [hdist_eq]
    -- Need: p * m * d * (2 * etaSum) ≤ 6 * q * n * n * (2 * synSum)
    have h1 : d * (2 * etaSum) ≤ 12 * n * etaSum := by
      have : d ≤ 6 * n := by omega
      calc d * (2 * etaSum) = 2 * (d * etaSum) := by rw [Nat.mul_left_comm]
        _ ≤ 2 * ((6 * n) * etaSum) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right etaSum this)
        _ = 12 * n * etaSum := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    calc p * m * d * (2 * etaSum)
        = (p * m) * (d * (2 * etaSum)) := by rw [Nat.mul_assoc]
      _ ≤ (p * m) * (12 * n * etaSum) := Nat.mul_le_mul_left (p * m) h1
      _ = 12 * n * (p * m * etaSum) := by
          rw [Nat.mul_comm (p * m) (12 * n * etaSum), Nat.mul_assoc (12 * n) etaSum (p * m),
              Nat.mul_comm etaSum (p * m)]
      _ ≤ 12 * n * (q * n * synSum) := Nat.mul_le_mul_left (12 * n) hltc_sum
      _ = 6 * q * n * n * (2 * synSum) := by
          calc 12 * n * (q * n * synSum)
              = 6 * 2 * n * (q * n * synSum) := rfl
            _ = 6 * q * n * n * (2 * synSum) := by
                simp only [Nat.mul_assoc]
                rw [Nat.mul_left_comm 2 n, Nat.mul_left_comm 2 q, Nat.mul_left_comm 2 n,
                    Nat.mul_left_comm n q]
  · -- Large defect: d * N ≤ 12 * etaSum; round to trivial homomorphism Perm.id N
    have htriv : IsCodeHom A (fun _ => Perm.id N) := by
      refine ⟨fun _ => Perm.comp_id_left _, fun _ _ => rfl, ?_⟩
      intro i
      have hev : ∀ (s : Nat) (w : Vec s), evalWord (fun _ : Fin s => Perm.id N) w = Perm.id N := by
        intro s
        induction s with
        | zero => intro _; rfl
        | succ s ih =>
          intro w
          simp only [evalWord]
          rw [ih (fun j => w j.castSucc)]
          cases w (Fin.last s) <;> simp [Perm.comp_id_left]
      exact hev n (A i)
    refine ⟨fun _ => Perm.id N, htriv, ?_⟩
    have hdist_le : finSum n (fun j => dhNum (orbitAction B j) (Perm.id N) (Nat.le_refl _)) ≤ n * N := by
      calc finSum n (fun j => dhNum (orbitAction B j) (Perm.id N) (Nat.le_refl _))
          ≤ finSum n (fun _ => N) := finSum_le (fun j => dhNum_le _ _ _)
        _ = n * N := finSum_const n N
    have hlarge : d * N ≤ 12 * etaSum := by omega
    have h1 : d * finSum n (fun j => dhNum (orbitAction B j) (Perm.id N) (Nat.le_refl _)) ≤ 12 * n * etaSum := by
      calc d * finSum n (fun j => dhNum (orbitAction B j) (Perm.id N) (Nat.le_refl _))
          ≤ d * (n * N) := Nat.mul_le_mul_left d hdist_le
        _ = n * (d * N) := by rw [Nat.mul_left_comm]
        _ ≤ n * (12 * etaSum) := Nat.mul_le_mul_left n hlarge
        _ = 12 * n * etaSum := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    calc p * m * d * finSum n (fun j => dhNum (orbitAction B j) (Perm.id N) (Nat.le_refl _))
        = (p * m) * (d * finSum n (fun j => dhNum (orbitAction B j) (Perm.id N) (Nat.le_refl _))) := by
          rw [Nat.mul_assoc]
      _ ≤ (p * m) * (12 * n * etaSum) := Nat.mul_le_mul_left (p * m) h1
      _ = 12 * n * (p * m * etaSum) := by
          rw [Nat.mul_comm (p * m) (12 * n * etaSum), Nat.mul_assoc (12 * n) etaSum (p * m),
              Nat.mul_comm etaSum (p * m)]
      _ ≤ 12 * n * (q * n * synSum) := Nat.mul_le_mul_left (12 * n) hltc_sum
      _ = 6 * q * n * n * (2 * synSum) := by
          calc 12 * n * (q * n * synSum)
              = 6 * 2 * n * (q * n * synSum) := rfl
            _ = 6 * q * n * n * (2 * synSum) := by
                simp only [Nat.mul_assoc]
                rw [Nat.mul_left_comm 2 n, Nat.mul_left_comm 2 q, Nat.mul_left_comm 2 n,
                    Nat.mul_left_comm n q]

/-! ### Multi-Orbit Disjoint Union Lifting -/

/-- Disjoint union of two permutations `p : Perm N1` and `q : Perm N2` in `Perm (N1 + N2)`. -/
def Perm.sum {N1 N2 : Nat} (p : Perm N1) (q : Perm N2) : Perm (N1 + N2) where
  toFun := fun x =>
    if h : x.val < N1 then
      let y := p.toFun ⟨x.val, h⟩
      ⟨y.val, Nat.lt_of_lt_of_le y.isLt (Nat.le_add_right N1 N2)⟩
    else
      let y := q.toFun ⟨x.val - N1, by omega⟩
      ⟨N1 + y.val, by omega⟩
  invFun := fun x =>
    if h : x.val < N1 then
      let y := p.invFun ⟨x.val, h⟩
      ⟨y.val, Nat.lt_of_lt_of_le y.isLt (Nat.le_add_right N1 N2)⟩
    else
      let y := q.invFun ⟨x.val - N1, by omega⟩
      ⟨N1 + y.val, by omega⟩
  left_inv := fun x => by
    by_cases h : x.val < N1
    · simp only [h, ↓reduceDIte, (p.toFun ⟨x.val, h⟩).isLt, p.left_inv]
    · simp only [h, ↓reduceDIte]
      have hge : ¬(N1 + (q.toFun ⟨x.val - N1, by omega⟩).val < N1) := by omega
      simp only [hge, ↓reduceDIte]
      apply Fin.ext
      have hsub : N1 + (q.toFun ⟨x.val - N1, by omega⟩).val - N1 =
          (q.toFun ⟨x.val - N1, by omega⟩).val := by omega
      simp only [hsub, q.left_inv]
      omega
  right_inv := fun x => by
    by_cases h : x.val < N1
    · simp only [h, ↓reduceDIte, (p.invFun ⟨x.val, h⟩).isLt, p.right_inv]
    · simp only [h, ↓reduceDIte]
      have hge : ¬(N1 + (q.invFun ⟨x.val - N1, by omega⟩).val < N1) := by omega
      simp only [hge, ↓reduceDIte]
      apply Fin.ext
      have hsub : N1 + (q.invFun ⟨x.val - N1, by omega⟩).val - N1 =
          (q.invFun ⟨x.val - N1, by omega⟩).val := by omega
      simp only [hsub, q.right_inv]
      omega

theorem Perm.sum_id {N1 N2 : Nat} : Perm.sum (Perm.id N1) (Perm.id N2) = Perm.id (N1 + N2) := by
  apply Perm.ext; intro x
  simp only [Perm.sum, Perm.id]
  by_cases h : x.val < N1
  · simp [h]
  · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega

theorem Perm.sum_comp {N1 N2 : Nat} (p1 q1 : Perm N1) (p2 q2 : Perm N2) :
    Perm.comp (Perm.sum p1 p2) (Perm.sum q1 q2) = Perm.sum (Perm.comp p1 q1) (Perm.comp p2 q2) := by
  apply Perm.ext; intro x
  simp only [Perm.comp, Perm.sum]
  by_cases h : x.val < N1
  · simp only [h, ↓reduceDIte, (q1.toFun ⟨x.val, h⟩).isLt]
  · simp only [h, ↓reduceDIte]
    have hge : ¬(N1 + (q2.toFun ⟨x.val - N1, by omega⟩).val < N1) := by omega
    simp only [hge, ↓reduceDIte]
    apply Fin.ext
    have hsub : N1 + (q2.toFun ⟨x.val - N1, by omega⟩).val - N1 =
        (q2.toFun ⟨x.val - N1, by omega⟩).val := by omega
    simp only [hsub]

theorem finSum_add_split (N1 N2 : Nat) (f : Fin (N1 + N2) → Nat) :
    finSum (N1 + N2) f =
    finSum N1 (fun x => f ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right N1 N2)⟩) +
    finSum N2 (fun y => f ⟨N1 + y.val, by omega⟩) := by
  induction N2 with
  | zero => simp [finSum]
  | succ N2 ih =>
    change finSum ((N1 + N2) + 1) f = _
    simp only [finSum]
    rw [ih (fun z => f z.castSucc)]
    rw [Nat.add_assoc]
    rfl

theorem dhNum_sum {N1 N2 : Nat} (p1 q1 : Perm N1) (p2 q2 : Perm N2) :
    dhNum (Perm.sum p1 p2) (Perm.sum q1 q2) (Nat.le_refl _) =
    dhNum p1 q1 (Nat.le_refl _) + dhNum p2 q2 (Nat.le_refl _) := by
  rw [dhNum_same, dhNum_same, dhNum_same]
  unfold finCount
  rw [finSum_add_split N1 N2]
  congr 1
  · apply finSum_congr; intro x
    simp only [Perm.sum, x.isLt, ↓reduceDIte]
  · apply finSum_congr; intro y
    have hge : ¬(N1 + y.val < N1) := by omega
    have hsub : N1 + y.val - N1 = y.val := by omega
    simp only [Perm.sum, hge, ↓reduceDIte, hsub]
    by_cases h : (p2.toFun y).val = (q2.toFun y).val
    · simp [h]
    · simp [h]

theorem evalWord_sum : {n N1 N2 : Nat} → (g1 : Fin n → Perm N1) → (g2 : Fin n → Perm N2) →
    (w : Vec n) →
    evalWord (fun j => Perm.sum (g1 j) (g2 j)) w = Perm.sum (evalWord g1 w) (evalWord g2 w)
  | 0, _, _, _, _, _ => Perm.sum_id.symm
  | n + 1, _, _, g1, g2, w => by
    simp only [evalWord]
    rw [evalWord_sum (fun j => g1 j.castSucc) (fun j => g2 j.castSucc) (fun j => w j.castSucc)]
    cases w (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Perm.sum_id, Perm.sum_comp]
    · simp only [↓reduceIte, Perm.sum_comp]

theorem isCodeHom_sum {m n N1 N2 : Nat} (A : MatrixF2 m n)
    (φ1 : Fin n → Perm N1) (φ2 : Fin n → Perm N2)
    (h1 : IsCodeHom A φ1) (h2 : IsCodeHom A φ2) :
    IsCodeHom A (fun j => Perm.sum (φ1 j) (φ2 j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; rw [Perm.sum_comp, h1.1 j, h2.1 j, Perm.sum_id]
  · intro i j; rw [Perm.sum_comp, Perm.sum_comp, h1.2.1 i j, h2.2.1 i j]
  · intro i; rw [evalWord_sum, h1.2.2 i, h2.2.2 i, Perm.sum_id]

/-- Total degree of a finite list of orbits. -/
def totalDeg {n : Nat} : List (Σ k : Nat, Fin k → Vec n) → Nat
  | [] => 0
  | ⟨k, _⟩ :: rest => 2 ^ k + totalDeg rest

/-- Multi-orbit commuting-involution action of `F_2^n` on `Fin (totalDeg orbits)`. -/
def multiOrbitAction {n : Nat} :
    (orbits : List (Σ k : Nat, Fin k → Vec n)) → Fin n → Perm (totalDeg orbits)
  | [], _ => Perm.id 0
  | ⟨_, B⟩ :: rest, j => Perm.sum (orbitAction B j) (multiOrbitAction rest j)

/-- Theorem A3 (Multi-Orbit Strict Degree-Preserving Stability Transfer):
    For EVERY binary linear code `A ∈ M_{m × n}(F_2)` with minimum distance `d ≤ n`
    and `(p / q)`-local testability, and EVERY finite disjoint union of orbits
    `orbits` (total degree `N = totalDeg orbits`), there exists a STRICT degree-`N`
    code homomorphism `φ : Fin n → Perm N` (`IsCodeHom A φ`) satisfying:
    `p * m * d * ∑_j dhNum (multiOrbitAction orbits j) (φ j) ≤ 6 * q * n^2 * ∑_i dhNum (evalWord (multiOrbitAction orbits) (A i)) Id`. -/
theorem ltc_multiorbit_strict_stability {m n d p q : Nat}
    (A : MatrixF2 m n) (hdist : HasMinDist A d) (hdle : d ≤ n)
    (hltc : IsLocallyTestable A p q) :
    ∀ orbits : List (Σ k : Nat, Fin k → Vec n),
      ∃ φ : Fin n → Perm (totalDeg orbits),
        IsCodeHom A φ ∧
        p * m * d * finSum n (fun j => dhNum (multiOrbitAction orbits j) (φ j) (Nat.le_refl _)) ≤
        6 * q * n * n * finSum m (fun i => dhNum (evalWord (multiOrbitAction orbits) (A i)) (Perm.id _) (Nat.le_refl _))
  | [] => by
    refine ⟨fun _ => Perm.id 0, ?_, ?_⟩
    · refine ⟨fun _ => Perm.comp_id_left _, fun _ _ => rfl, ?_⟩
      intro i
      apply Perm.ext; intro x; exact Fin.elim0 x
    · dsimp only [totalDeg, multiOrbitAction]
      have h0 : finSum n (fun _ => dhNum (Perm.id 0) (Perm.id 0) (Nat.le_refl _)) = 0 := by
        have h : ∀ _ : Fin n, dhNum (Perm.id 0) (Perm.id 0) (Nat.le_refl _) = 0 :=
          fun _ => dhNum_self_id
        rw [finSum_congr h, finSum_zero]
      rw [h0, Nat.mul_zero]
      exact Nat.zero_le _
  | ⟨k, B⟩ :: rest => by
    obtain ⟨φ1, hhom1, hbound1⟩ := ltc_strict_permutation_stability A hdist hdle hltc B
    obtain ⟨φ2, hhom2, hbound2⟩ := ltc_multiorbit_strict_stability A hdist hdle hltc rest
    refine ⟨fun j => Perm.sum (φ1 j) (φ2 j), isCodeHom_sum A φ1 φ2 hhom1 hhom2, ?_⟩
    dsimp only [totalDeg, multiOrbitAction]
    have hlhs : finSum n (fun j => dhNum (Perm.sum (orbitAction B j) (multiOrbitAction rest j))
          (Perm.sum (φ1 j) (φ2 j)) (Nat.le_refl _)) =
        finSum n (fun j => dhNum (orbitAction B j) (φ1 j) (Nat.le_refl _)) +
        finSum n (fun j => dhNum (multiOrbitAction rest j) (φ2 j) (Nat.le_refl _)) := by
      rw [← finSum_add]
      apply finSum_congr; intro j
      exact dhNum_sum (orbitAction B j) (φ1 j) (multiOrbitAction rest j) (φ2 j)
    have hrhs : finSum m (fun i => dhNum (evalWord (fun j => Perm.sum (orbitAction B j) (multiOrbitAction rest j)) (A i))
          (Perm.id (2 ^ k + totalDeg rest)) (Nat.le_refl _)) =
        finSum m (fun i => dhNum (evalWord (orbitAction B) (A i)) (Perm.id (2 ^ k)) (Nat.le_refl _)) +
        finSum m (fun i => dhNum (evalWord (multiOrbitAction rest) (A i)) (Perm.id (totalDeg rest)) (Nat.le_refl _)) := by
      rw [← finSum_add]
      apply finSum_congr; intro i
      rw [evalWord_sum (orbitAction B) (multiOrbitAction rest) (A i), ← Perm.sum_id]
      exact dhNum_sum _ _ _ _
    rw [hlhs, hrhs, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add hbound1 hbound2

end Form20210

/-! ## Section 6: Axiom Audit -/

#print axioms Form20210.er_order_two
#print axioms Form20210.er_comm_defect
#print axioms Form20210.er_flexible_dist_lower_bound
#print axioms Form20210.nilpotent_blocking_delta_sq
#print axioms Form20210.orbit_syndrome_identity
#print axioms Form20210.small_defect_exact_rounding
#print axioms Form20210.ltc_strict_permutation_stability
#print axioms Form20210.ltc_multiorbit_strict_stability

