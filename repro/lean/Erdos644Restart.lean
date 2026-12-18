/-!
# Erdős Problem #644: Transversal Upper Bounds for `r ∈ {8, 9, 10}` via Two-Attempt Restart and Primal Covering Certificates

Author: Keven Crick (ORCID: 0009-0005-1705-5205)
Kernel: Pure Lean 4.37.0 `Init` (zero external libraries, zero `sorry`, zero `native_decide`).

Proves for every `k ≥ 1` and every `k`-uniform hypergraph `H` (finite or infinite) on any
vertex type `V` with `[DecidableEq V]`:
- `erdos644_r8_4_5`:    `PropR H 8  → HasTransversal H (4 * k / 5 + 2)`
- `erdos644_r9_11_15`:  `PropR H 9  → HasTransversal H (11 * k / 15 + 2)`
- `erdos644_r10_17_25`: `PropR H 10 → HasTransversal H (17 * k / 25 + 2)`
together with the corresponding `PropRDist` theorems (`max(r - 1, ⌊a·k⌋ + 2)` for all `k ≥ 1`,
and `⌊a·k⌋ + 2` above the exact small-`k` cutoffs) and exact dominance comparisons.
-/

namespace Erdos644Restart

/-! ## Section 0: Elementary `Nat` and `List`-Set Helpers -/

def natMin (a b : Nat) : Nat := if a ≤ b then a else b
def natMax (a b : Nat) : Nat := if a ≤ b then b else a

theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  unfold natMin; split <;> omega

theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  unfold natMin; split <;> omega

theorem le_natMin {c a b : Nat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ natMin a b := by
  unfold natMin; split <;> omega

theorem left_le_natMax (a b : Nat) : a ≤ natMax a b := by
  unfold natMax; split <;> omega

theorem right_le_natMax (a b : Nat) : b ≤ natMax a b := by
  unfold natMax; split <;> omega

theorem natMax_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : natMax a b ≤ c := by
  unfold natMax; split <;> omega

/-- Integer ceiling division `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

theorem le_ceilDiv_mul {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt := Nat.mod_lt (a + b - 1) hb
  have hcomm : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
  omega

theorem ceilDiv_mul_lt {a b : Nat} (hb : 0 < b) : ceilDiv a b * b < a + b := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hcomm : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
  omega

theorem mul_le_ceilDiv {x a b : Nat} (hb : 0 < b) (h : x * b ≤ a) : x ≤ ceilDiv a b := by
  by_cases hle : x ≤ ceilDiv a b
  · exact hle
  · exfalso
    have hgt : ceilDiv a b + 1 ≤ x := by omega
    have hm : (ceilDiv a b + 1) * b ≤ x * b := Nat.mul_le_mul_right b hgt
    have hge := le_ceilDiv_mul (a := a) hb
    have hadd : (ceilDiv a b + 1) * b = ceilDiv a b * b + b := Nat.succ_mul _ _
    omega

theorem le_of_mul_le_mul_pos_left {c a b : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hgt : b < a := by omega
    have hm : c * b < c * a := Nat.mul_lt_mul_of_pos_left hgt hc
    omega

theorem le_of_mul_le_mul_pos_right {c a b : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c] at h
  exact le_of_mul_le_mul_pos_left hc h

theorem div_lt_succ_mul {a b : Nat} (hb : 0 < b) : a < (a / b + 1) * b := by
  have hmod := Nat.div_add_mod a b
  have hlt := Nat.mod_lt a hb
  have h1 : (a / b + 1) * b = b * (a / b) + b := by
    rw [Nat.succ_mul, Nat.mul_comm]
  omega

theorem two_div_succ_le {a S : Nat} (hS : 0 < S) :
    (2 * a) / S + 1 ≤ 2 * (a / S) + 2 := by
  have hlt : a < (a / S + 1) * S := div_lt_succ_mul hS
  have h2 : 2 * a < (2 * (a / S) + 2) * S := by
    have : (2 * (a / S) + 2) * S = 2 * ((a / S + 1) * S) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
    omega
  have hdiv : (2 * a) / S < 2 * (a / S) + 2 := by
    by_cases h : (2 * a) / S < 2 * (a / S) + 2
    · exact h
    · exfalso
      have hge : 2 * (a / S) + 2 ≤ (2 * a) / S := by omega
      have hm : (2 * (a / S) + 2) * S ≤ ((2 * a) / S) * S := Nat.mul_le_mul_right S hge
      have hle : ((2 * a) / S) * S ≤ 2 * a := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (2 * a) S
      omega
  omega

/-- Duplicate-free list predicate. -/
def NoDup {V : Type u} : List V → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

/-- Deduplicate a list preserving membership and not increasing length. -/
def dedup {V : Type u} [DecidableEq V] : List V → List V
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem mem_dedup {V : Type u} [DecidableEq V] (xs : List V) (v : V) :
    v ∈ dedup xs ↔ v ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup]
    split
    · rename_i hx
      rw [ih]
      constructor
      · intro h; exact List.mem_cons_of_mem x h
      · intro h
        cases List.mem_cons.mp h with
        | inl heq => subst heq; exact hx
        | inr hrest => exact hrest
    · simp only [List.mem_cons, ih]

theorem nodup_dedup {V : Type u} [DecidableEq V] (xs : List V) : NoDup (dedup xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i hnx
      refine ⟨?_, ih⟩
      intro hmem
      exact hnx ((mem_dedup xs x).mp hmem)

theorem length_dedup_le {V : Type u} [DecidableEq V] (xs : List V) :
    (dedup xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup]
    split
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

/-- List-set intersection `A ∩ B` (elements of `A` that lie in `B`). -/
def setInter {V : Type u} [DecidableEq V] (A B : List V) : List V :=
  A.filter (fun v => decide (v ∈ B))

/-- List-set difference `A \ B` (elements of `A` not in `B`). -/
def setDiff {V : Type u} [DecidableEq V] (A B : List V) : List V :=
  A.filter (fun v => decide (v ∉ B))

theorem mem_setInter {V : Type u} [DecidableEq V] {A B : List V} {v : V} :
    v ∈ setInter A B ↔ v ∈ A ∧ v ∈ B := by
  unfold setInter
  simp [List.mem_filter]

theorem mem_setDiff {V : Type u} [DecidableEq V] {A B : List V} {v : V} :
    v ∈ setDiff A B ↔ v ∈ A ∧ v ∉ B := by
  unfold setDiff
  simp [List.mem_filter]

theorem nodup_filter {V : Type u} (p : V → Bool) {xs : List V} (h : NoDup xs) :
    NoDup (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rcases h with ⟨hnx, hnd⟩
    simp only [List.filter]
    cases hp : p x
    · exact ih hnd
    · refine ⟨?_, ih hnd⟩
      intro hm
      exact hnx (List.mem_filter.mp hm).1

theorem nodup_setInter {V : Type u} [DecidableEq V] {A B : List V} (h : NoDup A) :
    NoDup (setInter A B) := nodup_filter _ h

theorem nodup_setDiff {V : Type u} [DecidableEq V] {A B : List V} (h : NoDup A) :
    NoDup (setDiff A B) := nodup_filter _ h

theorem length_setInter_add_setDiff {V : Type u} [DecidableEq V] (A B : List V) :
    (setInter A B).length + (setDiff A B).length = A.length := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    unfold setInter setDiff at ih ⊢
    simp only [List.filter, List.length_cons]
    by_cases hx : x ∈ B
    · simp only [hx, decide_true, decide_false, not_true_eq_false, List.length_cons]
      omega
    · simp only [hx, decide_false, not_false_eq_true, decide_true, List.length_cons]
      omega

theorem nodup_length_le_of_subset {V : Type u} [DecidableEq V] {A B : List V}
    (hA : NoDup A) (hsub : ∀ v, v ∈ A → v ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rcases hA with ⟨hnx, hnd⟩
    have hxB : x ∈ B := hsub x (List.mem_cons_self ..)
    let B' := B.erase x
    have hsub' : ∀ v, v ∈ xs → v ∈ B' := by
      intro v hv
      have hne : v ≠ x := fun heq => hnx (heq ▸ hv)
      have hvB : v ∈ B := hsub v (List.mem_cons_of_mem x hv)
      exact (List.mem_erase_of_ne hne).mpr hvB
    have hlen' : xs.length ≤ B'.length := ih hnd hsub'
    have hlenB : B'.length + 1 = B.length := by
      have h1 := List.length_erase_of_mem hxB
      have hpos : 0 < B.length := List.length_pos_of_mem hxB
      dsimp only [B']
      omega
    simp only [List.length_cons]
    omega

theorem length_setInter_comm {V : Type u} [DecidableEq V] {A B : List V}
    (hA : NoDup A) (hB : NoDup B) :
    (setInter A B).length = (setInter B A).length := by
  have h1 : (setInter A B).length ≤ (setInter B A).length :=
    nodup_length_le_of_subset (nodup_setInter hA) (fun v hv => by
      rcases mem_setInter.mp hv with ⟨ha, hb⟩
      exact mem_setInter.mpr ⟨hb, ha⟩)
  have h2 : (setInter B A).length ≤ (setInter A B).length :=
    nodup_length_le_of_subset (nodup_setInter hB) (fun v hv => by
      rcases mem_setInter.mp hv with ⟨hb, ha⟩
      exact mem_setInter.mpr ⟨ha, hb⟩)
  omega

theorem mem_take_imp {V : Type u} {xs : List V} {n : Nat} {v : V}
    (h : v ∈ xs.take n) : v ∈ xs := by
  induction xs generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.take_succ_cons, List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inl heq
      | inr hrest => exact Or.inr (ih hrest)

theorem mem_drop_imp {V : Type u} {xs : List V} {n : Nat} {v : V}
    (h : v ∈ xs.drop n) : v ∈ xs := by
  induction xs generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => exact h
    | succ n =>
      simp only [List.drop_succ_cons] at h
      exact List.mem_cons_of_mem x (ih h)

theorem mem_take_or_drop {V : Type u} (xs : List V) (n : Nat) {v : V}
    (h : v ∈ xs) : v ∈ xs.take n ∨ v ∈ xs.drop n := by
  have hEq : xs.take n ++ xs.drop n = xs := List.take_append_drop n xs
  rw [← hEq] at h
  exact List.mem_append.mp h

/-! ## Section 1: Erdős #644 Definitions & Convention Equivalence -/

/-- Set-extensional equality of two lists representing finite vertex sets. -/
def SameSet {V : Type u} (A B : List V) : Prop :=
  ∀ x, x ∈ A ↔ x ∈ B

/-- Pairwise distinctness of finite sets up to set extensionality. -/
def PairwiseDistinctSets {V : Type u} : List (List V) → Prop
  | [] => True
  | A :: rest => (∀ B ∈ rest, ¬ SameSet A B) ∧ PairwiseDistinctSets rest

/-- A `k`-uniform hypergraph `H` over ground set `V` (finite or infinite). -/
def Uniform {V : Type u} (H : List V → Prop) (k : Nat) : Prop :=
  ∀ E, H E → NoDup E ∧ E.length = k

/-- Existence of a transversal (vertex cover) of size at most `t`. -/
def HasTransversal {V : Type u} (H : List V → Prop) (t : Nat) : Prop :=
  ∃ T : List V, NoDup T ∧ T.length ≤ t ∧ ∀ E, H E → ∃ v ∈ T, v ∈ E

/-- A finite edge subfamily admits a transversal of size at most 2. -/
def Has2Transversal {V : Type u} (F : List (List V)) : Prop :=
  ∃ T : List V, T.length ≤ 2 ∧ ∀ E ∈ F, ∃ v ∈ T, v ∈ E

/-- Property `(r, 2)` under the at-most-`r`-edges convention `P_r`. -/
def PropR {V : Type u} (H : List V → Prop) (r : Nat) : Prop :=
  ∀ F : List (List V), F.length ≤ r → (∀ E ∈ F, H E) → Has2Transversal F

/-- Property `(r, 2)` under the strictly-`r`-distinct-edges convention `P_r^dist`. -/
def PropRDist {V : Type u} (H : List V → Prop) (r : Nat) : Prop :=
  ∀ F : List (List V), F.length = r → PairwiseDistinctSets F →
    (∀ E ∈ F, H E) → Has2Transversal F

/-- `b`-avoidability: every vertex list of length `≤ b` is missed by some edge of `H`. -/
def Avoidable {V : Type u} (H : List V → Prop) (b : Nat) : Prop :=
  ∀ T : List V, T.length ≤ b → ∃ E, H E ∧ ∀ v ∈ T, v ∉ E

theorem avoidable_of_not_hasTransversal {V : Type u} [DecidableEq V]
    {H : List V → Prop} {b : Nat} (hnot : ¬ HasTransversal H b) :
    Avoidable H b := by
  intro T hTlen
  let T' := dedup T
  have hnd : NoDup T' := nodup_dedup T
  have hlen' : T'.length ≤ b := Nat.le_trans (length_dedup_le T) hTlen
  apply Classical.byContradiction
  intro hno
  apply hnot
  refine ⟨T', hnd, hlen', ?_⟩
  intro E hE
  apply Classical.byContradiction
  intro hmiss
  apply hno
  refine ⟨E, hE, ?_⟩
  intro v hvT hvE
  apply hmiss
  exact ⟨v, (mem_dedup T v).mpr hvT, hvE⟩

/-- Construct `m` pairwise set-distinct edges from `b`-avoidability whenever `m ≤ b + 1` and `k ≥ 1`. -/
theorem exists_distinct_edges {V : Type u} {H : List V → Prop} {k b : Nat}
    (hk : 0 < k) (hU : Uniform H k) (hAv : Avoidable H b) :
    ∀ m, m ≤ b + 1 →
      ∃ L : List (List V), L.length = m ∧ PairwiseDistinctSets L ∧ ∀ E ∈ L, H E := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨[], rfl, trivial, fun _ h => nomatch h⟩
  | succ m ih =>
    intro hmb
    have hmle : m ≤ b := by omega
    rcases ih (by omega) with ⟨L, hLlen, hLdist, hLH⟩
    -- Pick one representative vertex from each edge in L
    have hexRep : ∀ L0 : List (List V), (∀ E ∈ L0, H E) →
        ∃ T : List V, T.length = L0.length ∧ ∀ E ∈ L0, ∃ v ∈ T, v ∈ E := by
      intro L0
      induction L0 with
      | nil => intro _; exact ⟨[], rfl, fun _ h => nomatch h⟩
      | cons E0 rest ihr =>
        intro hH0
        rcases ihr (fun E hE => hH0 E (List.mem_cons_of_mem E0 hE)) with ⟨Tr, hTrlen, hTrhit⟩
        have hE0len : E0.length = k := (hU E0 (hH0 E0 (List.mem_cons_self ..))).2
        cases hE0 : E0 with
        | nil => rw [hE0] at hE0len; simp at hE0len; omega
        | cons v0 _ =>
          refine ⟨v0 :: Tr, by simp [hTrlen], ?_⟩
          intro E hE
          cases List.mem_cons.mp hE with
          | inl heq =>
            rcases heq with rfl
            exact ⟨v0, List.mem_cons_self .., List.mem_cons_self ..⟩
          | inr hrest =>
            rcases hTrhit E hrest with ⟨v, hvTr, hvE⟩
            exact ⟨v, List.mem_cons_of_mem v0 hvTr, hvE⟩
    rcases hexRep L hLH with ⟨T, hTlen, hThit⟩
    have hTb : T.length ≤ b := by omega
    rcases hAv T hTb with ⟨Enew, hEnewH, hEnewMiss⟩
    refine ⟨Enew :: L, by simp [hLlen], ?_, ?_⟩
    · refine ⟨?_, hLdist⟩
      intro B hBL hsame
      rcases hThit B hBL with ⟨v, hvT, hvB⟩
      exact hEnewMiss v hvT ((hsame v).mpr hvB)
    · intro E hE
      cases List.mem_cons.mp hE with
      | inl heq => subst heq; exact hEnewH
      | inr hrest => exact hLH E hrest

/-- Deduplicate a list of sets up to `SameSet` (noncomputably via classical choice). -/
theorem dedup_sets {V : Type u} (F : List (List V)) :
    ∃ F' : List (List V), F'.length ≤ F.length ∧ PairwiseDistinctSets F' ∧
      (∀ E ∈ F', E ∈ F) ∧ (∀ E ∈ F, ∃ E' ∈ F', SameSet E E') := by
  induction F with
  | nil =>
    exact ⟨[], Nat.le_refl 0, trivial, fun _ h => h, fun _ h => nomatch h⟩
  | cons A rest ih =>
    rcases ih with ⟨F', hlen, hdist, hsub, hcov⟩
    by_cases hex : ∃ B ∈ F', SameSet A B
    · rcases hex with ⟨B, hBF', hAB⟩
      refine ⟨F', by simp; omega, hdist, ?_, ?_⟩
      · intro E hE; exact List.mem_cons_of_mem A (hsub E hE)
      · intro E hE
        cases List.mem_cons.mp hE with
        | inl heq => subst heq; exact ⟨B, hBF', hAB⟩
        | inr hrest => exact hcov E hrest
    · refine ⟨A :: F', by simp; omega, ⟨?_, hdist⟩, ?_, ?_⟩
      · intro B hBF' hAB
        exact hex ⟨B, hBF', hAB⟩
      · intro E hE
        cases List.mem_cons.mp hE with
        | inl heq => rw [heq]; exact List.mem_cons_self ..
        | inr hrest => exact List.mem_cons_of_mem A (hsub E hrest)
      · intro E hE
        cases List.mem_cons.mp hE with
        | inl heq => rw [heq]; exact ⟨A, List.mem_cons_self .., fun _ => Iff.rfl⟩
        | inr hrest =>
          rcases hcov E hrest with ⟨E', hE'F', hEE'⟩
          exact ⟨E', List.mem_cons_of_mem A hE'F', hEE'⟩

/-- Pad a `PairwiseDistinctSets` list of length `≤ r` to exact length `r` from a pool of `r`
    pairwise distinct sets. -/
theorem pad_distinct_sets {V : Type u} {H : List V → Prop} {r : Nat}
    (pool : List (List V)) (hPdist : PairwiseDistinctSets pool) (hPH : ∀ E ∈ pool, H E) :
    ∀ (F : List (List V)), PairwiseDistinctSets F → (∀ E ∈ F, H E) →
      F.length ≤ r → r ≤ pool.length →
      ∃ G : List (List V), G.length = r ∧ PairwiseDistinctSets G ∧
        (∀ E ∈ G, H E) ∧ (∀ E ∈ F, E ∈ G) := by
  intro F hFdist hFH hFle hrle
  -- Prove by induction on `d = r - F.length`
  suffices ∀ d (F0 : List (List V)), F0.length + d = r → PairwiseDistinctSets F0 →
      (∀ E ∈ F0, H E) →
      ∃ G : List (List V), G.length = r ∧ PairwiseDistinctSets G ∧
        (∀ E ∈ G, H E) ∧ (∀ E ∈ F0, E ∈ G) by
    exact this (r - F.length) F (by omega) hFdist hFH
  intro d
  induction d with
  | zero =>
    intro F0 hlen hdist hH
    exact ⟨F0, by omega, hdist, hH, fun _ h => h⟩
  | succ d ih =>
    intro F0 hlen hdist hH
    -- Some element of `pool` is not SameSet to any element of `F0`, because `F0.length < pool.length`
    have hlt : F0.length < pool.length := by omega
    have hexNew : ∃ E ∈ pool, ∀ B ∈ F0, ¬ SameSet E B := by
      apply Classical.byContradiction
      intro hno
      -- Every E ∈ pool matches some B ∈ F0 via SameSet; since pool is PairwiseDistinctSets,
      -- this injection would force pool.length ≤ F0.length!
      have hcard : ∀ (P Q : List (List V)), PairwiseDistinctSets P →
          (∀ E ∈ P, ∃ B ∈ Q, SameSet E B) → P.length ≤ Q.length := by
        intro P
        induction P with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons A prest ihp =>
          intro Q hP hmap
          rcases hP with ⟨hAnot, hprest⟩
          rcases hmap A (List.mem_cons_self ..) with ⟨B, hBQ, hAB⟩
          -- Remove first element of Q matching B (using classical erase on index)
          have hSplit : ∃ Q1 Q2 : List (List V), Q = Q1 ++ B :: Q2 := List.append_of_mem hBQ
          rcases hSplit with ⟨Q1, Q2, hQeq⟩
          let Q' := Q1 ++ Q2
          have hmap' : ∀ E ∈ prest, ∃ C ∈ Q', SameSet E C := by
            intro E hE
            rcases hmap E (List.mem_cons_of_mem A hE) with ⟨C, hCQ, hEC⟩
            rw [hQeq] at hCQ
            cases List.mem_append.mp hCQ with
            | inl h1 => exact ⟨C, List.mem_append_left Q2 h1, hEC⟩
            | inr h2 =>
              cases List.mem_cons.mp h2 with
              | inl heq =>
                exfalso
                subst heq
                exact hAnot E hE (fun x => (hAB x).trans (hEC x).symm)
              | inr h3 => exact ⟨C, List.mem_append_right Q1 h3, hEC⟩
          have hle' := ihp Q' hprest hmap'
          have hQlen : Q.length = Q'.length + 1 := by
            rw [hQeq]; simp [Q']; omega
          simp only [List.length_cons]
          omega
      have hmap : ∀ E ∈ pool, ∃ B ∈ F0, SameSet E B := by
        intro E hE
        apply Classical.byContradiction
        intro hnot
        apply hno
        refine ⟨E, hE, ?_⟩
        intro B hBF0 hEB
        exact hnot ⟨B, hBF0, hEB⟩
      have hle := hcard pool F0 hPdist hmap
      omega
    rcases hexNew with ⟨Enew, hEnewP, hEnewNot⟩
    have hF1dist : PairwiseDistinctSets (Enew :: F0) := ⟨hEnewNot, hdist⟩
    have hF1H : ∀ E ∈ Enew :: F0, H E := by
      intro E hE
      cases List.mem_cons.mp hE with
      | inl heq => rw [heq]; exact hPH Enew hEnewP
      | inr hrest => exact hH E hrest
    rcases ih (Enew :: F0) (by simp; omega) hF1dist hF1H with ⟨G, hGlen, hGdist, hGH, hGsub⟩
    exact ⟨G, hGlen, hGdist, hGH, fun E hE => hGsub E (List.mem_cons_of_mem Enew hE)⟩

/-- **Convention Equivalence Lemma:** Under `k ≥ 1`, `r ≥ 1`, `b ≥ r - 1`, and `b`-avoidability,
    the strictly-`r`-distinct convention `PropRDist H r` implies `PropR H r`. -/
theorem propR_of_propRDist {V : Type u} {H : List V → Prop} {k r b : Nat}
    (hk : 0 < k) (hr : 0 < r) (hbr : r - 1 ≤ b)
    (hU : Uniform H k) (hAv : Avoidable H b) (hDist : PropRDist H r) :
    PropR H r := by
  have hrb1 : r ≤ b + 1 := by omega
  rcases exists_distinct_edges hk hU hAv r hrb1 with ⟨pool, hPlen, hPdist, hPH⟩
  intro F hFlen hFH
  rcases dedup_sets F with ⟨F', hF'len, hF'dist, hF'sub, hF'cov⟩
  have hF'H : ∀ E ∈ F', H E := fun E hE => hFH E (hF'sub E hE)
  rcases pad_distinct_sets pool hPdist hPH F' hF'dist hF'H (Nat.le_trans hF'len hFlen) (by omega) with
    ⟨G, hGlen, hGdist, hGH, hGsub⟩
  rcases hDist G hGlen hGdist hGH with ⟨T, hTlen, hThit⟩
  refine ⟨T, hTlen, ?_⟩
  intro E hEF
  rcases hF'cov E hEF with ⟨E', hE'F', hEE'⟩
  rcases hThit E' (hGsub E' hE'F') with ⟨v, hvT, hvE'⟩
  exact ⟨v, hvT, (hEE' v).mpr hvE'⟩

/-! ## Section 2: Good Triples & Exact Polytope-Clipped Avoidance -/

/-- Three edges form a good triple if they have empty triple intersection. -/
def GoodTriple {V : Type u} (A1 A2 A3 : List V) : Prop :=
  ∀ v, v ∈ A1 → v ∈ A2 → v ∉ A3

/-- Six atoms of a good triple `(A1, A2, A3)`:
    `P0 = A1 ∩ A2`, `P1 = A1 ∩ A3`, `P2 = A2 ∩ A3`,
    `Q0 = A3 \ (A1 ∪ A2)`, `Q1 = A2 \ (A1 ∪ A3)`, `Q2 = A1 \ (A2 ∪ A3)`. -/
def atomP0 {V : Type u} [DecidableEq V] (A1 A2 _A3 : List V) : List V := setInter A1 A2
def atomP1 {V : Type u} [DecidableEq V] (A1 _A2 A3 : List V) : List V := setInter A1 A3
def atomP2 {V : Type u} [DecidableEq V] (_A1 A2 A3 : List V) : List V := setInter A2 A3
def atomQ0 {V : Type u} [DecidableEq V] (A1 A2 A3 : List V) : List V := setDiff (setDiff A3 A1) A2
def atomQ1 {V : Type u} [DecidableEq V] (A1 A2 A3 : List V) : List V := setDiff (setDiff A2 A1) A3
def atomQ2 {V : Type u} [DecidableEq V] (A1 A2 A3 : List V) : List V := setDiff (setDiff A1 A2) A3

theorem atom_sum_A1 {V : Type u} [DecidableEq V] {A1 A2 A3 : List V}
    (hnd : NoDup A1) (hgt : GoodTriple A1 A2 A3) :
    (atomP0 A1 A2 A3).length + (atomP1 A1 A2 A3).length + (atomQ2 A1 A2 A3).length = A1.length := by
  unfold atomP0 atomP1 atomQ2
  have h1 := length_setInter_add_setDiff A1 A2
  have h2 := length_setInter_add_setDiff (setDiff A1 A2) A3
  -- On a good triple, `setInter (setDiff A1 A2) A3` has same elements as `setInter A1 A3`
  have heqLen : (setInter (setDiff A1 A2) A3).length = (setInter A1 A3).length := by
    have hle1 : (setInter (setDiff A1 A2) A3).length ≤ (setInter A1 A3).length :=
      nodup_length_le_of_subset (nodup_setInter (nodup_setDiff hnd)) (fun v hv => by
        rcases mem_setInter.mp hv with ⟨hd, h3⟩
        exact mem_setInter.mpr ⟨(mem_setDiff.mp hd).1, h3⟩)
    have hle2 : (setInter A1 A3).length ≤ (setInter (setDiff A1 A2) A3).length :=
      nodup_length_le_of_subset (nodup_setInter hnd) (fun v hv => by
        rcases mem_setInter.mp hv with ⟨h1v, h3v⟩
        have hn2 : v ∉ A2 := fun h2v => hgt v h1v h2v h3v
        exact mem_setInter.mpr ⟨mem_setDiff.mpr ⟨h1v, hn2⟩, h3v⟩)
    omega
  omega

theorem atom_sum_A2 {V : Type u} [DecidableEq V] {A1 A2 A3 : List V}
    (hnd1 : NoDup A1) (hnd2 : NoDup A2) (hgt : GoodTriple A1 A2 A3) :
    (atomP0 A1 A2 A3).length + (atomP2 A1 A2 A3).length + (atomQ1 A1 A2 A3).length = A2.length := by
  unfold atomP0 atomP2 atomQ1
  have h1 := length_setInter_add_setDiff A2 A1
  have h2 := length_setInter_add_setDiff (setDiff A2 A1) A3
  have hcomm := length_setInter_comm hnd1 hnd2
  have heqLen : (setInter (setDiff A2 A1) A3).length = (setInter A2 A3).length := by
    have hle1 : (setInter (setDiff A2 A1) A3).length ≤ (setInter A2 A3).length :=
      nodup_length_le_of_subset (nodup_setInter (nodup_setDiff hnd2)) (fun v hv => by
        rcases mem_setInter.mp hv with ⟨hd, h3⟩
        exact mem_setInter.mpr ⟨(mem_setDiff.mp hd).1, h3⟩)
    have hle2 : (setInter A2 A3).length ≤ (setInter (setDiff A2 A1) A3).length :=
      nodup_length_le_of_subset (nodup_setInter hnd2) (fun v hv => by
        rcases mem_setInter.mp hv with ⟨h2v, h3v⟩
        have hn1 : v ∉ A1 := fun h1v => hgt v h1v h2v h3v
        exact mem_setInter.mpr ⟨mem_setDiff.mpr ⟨h2v, hn1⟩, h3v⟩)
    omega
  omega

theorem atom_sum_A3 {V : Type u} [DecidableEq V] {A1 A2 A3 : List V}
    (hnd1 : NoDup A1) (hnd2 : NoDup A2) (hnd3 : NoDup A3) (hgt : GoodTriple A1 A2 A3) :
    (atomP1 A1 A2 A3).length + (atomP2 A1 A2 A3).length + (atomQ0 A1 A2 A3).length = A3.length := by
  unfold atomP1 atomP2 atomQ0
  have h1 := length_setInter_add_setDiff A3 A1
  have h2 := length_setInter_add_setDiff (setDiff A3 A1) A2
  have hcomm1 := length_setInter_comm hnd1 hnd3
  have hcomm2 := length_setInter_comm hnd2 hnd3
  have heqLen : (setInter (setDiff A3 A1) A2).length = (setInter A3 A2).length := by
    have hle1 : (setInter (setDiff A3 A1) A2).length ≤ (setInter A3 A2).length :=
      nodup_length_le_of_subset (nodup_setInter (nodup_setDiff hnd3)) (fun v hv => by
        rcases mem_setInter.mp hv with ⟨hd, h2⟩
        exact mem_setInter.mpr ⟨(mem_setDiff.mp hd).1, h2⟩)
    have hle2 : (setInter A3 A2).length ≤ (setInter (setDiff A3 A1) A2).length :=
      nodup_length_le_of_subset (nodup_setInter hnd3) (fun v hv => by
        rcases mem_setInter.mp hv with ⟨h3v, h2v⟩
        have hn1 : v ∉ A1 := fun h1v => hgt v h1v h2v h3v
        exact mem_setInter.mpr ⟨mem_setDiff.mpr ⟨h3v, hn1⟩, h2v⟩)
    omega
  omega

/-- Every 2-transversal `T` of a good triple `(A1, A2, A3)` contains two vertices `u, v ∈ T`
    falling into one of the six complete bipartite graphs `(P0,P1), (P0,P2), (P1,P2),
    (P0,Q0), (P1,Q1), (P2,Q2)`. -/
theorem goodTriple_two_transversal {V : Type u} [DecidableEq V] {A1 A2 A3 : List V}
    (hgt : GoodTriple A1 A2 A3) {T : List V} (hTlen : T.length ≤ 2)
    (h1 : ∃ v ∈ T, v ∈ A1) (h2 : ∃ v ∈ T, v ∈ A2) (h3 : ∃ v ∈ T, v ∈ A3) :
    ∃ u ∈ T, ∃ v ∈ T,
      (u ∈ atomP0 A1 A2 A3 ∧ v ∈ atomP1 A1 A2 A3) ∨
      (u ∈ atomP0 A1 A2 A3 ∧ v ∈ atomP2 A1 A2 A3) ∨
      (u ∈ atomP1 A1 A2 A3 ∧ v ∈ atomP2 A1 A2 A3) ∨
      (u ∈ atomP0 A1 A2 A3 ∧ v ∈ atomQ0 A1 A2 A3) ∨
      (u ∈ atomP1 A1 A2 A3 ∧ v ∈ atomQ1 A1 A2 A3) ∨
      (u ∈ atomP2 A1 A2 A3 ∧ v ∈ atomQ2 A1 A2 A3) := by
  cases T with
  | nil => rcases h1 with ⟨_, h, _⟩; cases h
  | cons a rest =>
    cases rest with
    | nil =>
      rcases h1 with ⟨v1, hv1, hA1⟩
      rcases h2 with ⟨v2, hv2, hA2⟩
      rcases h3 with ⟨v3, hv3, hA3⟩
      simp at hv1 hv2 hv3
      rw [hv1] at hA1; rw [hv2] at hA2; rw [hv3] at hA3
      exact absurd hA3 (hgt a hA1 hA2)
    | cons b rest2 =>
      cases rest2 with
      | cons _ _ => simp at hTlen
      | nil =>
        -- T = [a, b]
        have hmem_a : a ∈ [a, b] := List.mem_cons_self ..
        have hmem_b : b ∈ [a, b] := List.mem_cons_of_mem a (List.mem_cons_self ..)
        have h1' : a ∈ A1 ∨ b ∈ A1 := by
          rcases h1 with ⟨v, hv, hA⟩; simp at hv; cases hv <;> subst_vars <;> simp [hA]
        have h2' : a ∈ A2 ∨ b ∈ A2 := by
          rcases h2 with ⟨v, hv, hA⟩; simp at hv; cases hv <;> subst_vars <;> simp [hA]
        have h3' : a ∈ A3 ∨ b ∈ A3 := by
          rcases h3 with ⟨v, hv, hA⟩; simp at hv; cases hv <;> subst_vars <;> simp [hA]
        by_cases ha1 : a ∈ A1 <;> by_cases ha2 : a ∈ A2 <;> by_cases ha3 : a ∈ A3
        · exact absurd ha3 (hgt a ha1 ha2)
        · -- a ∈ P0, so b ∈ A3
          have hb3 : b ∈ A3 := by cases h3' with | inl h => exact absurd h ha3 | inr h => exact h
          by_cases hb1 : b ∈ A1
          · exact ⟨a, hmem_a, b, hmem_b, Or.inl ⟨mem_setInter.mpr ⟨ha1, ha2⟩, mem_setInter.mpr ⟨hb1, hb3⟩⟩⟩
          · by_cases hb2 : b ∈ A2
            · exact ⟨a, hmem_a, b, hmem_b, Or.inr (Or.inl ⟨mem_setInter.mpr ⟨ha1, ha2⟩, mem_setInter.mpr ⟨hb2, hb3⟩⟩)⟩
            · exact ⟨a, hmem_a, b, hmem_b, Or.inr (Or.inr (Or.inr (Or.inl ⟨mem_setInter.mpr ⟨ha1, ha2⟩,
                mem_setDiff.mpr ⟨mem_setDiff.mpr ⟨hb3, hb1⟩, hb2⟩⟩)))⟩
        · -- a ∈ P1, so b ∈ A2
          have hb2 : b ∈ A2 := by cases h2' with | inl h => exact absurd h ha2 | inr h => exact h
          by_cases hb1 : b ∈ A1
          · exact ⟨b, hmem_b, a, hmem_a, Or.inl ⟨mem_setInter.mpr ⟨hb1, hb2⟩, mem_setInter.mpr ⟨ha1, ha3⟩⟩⟩
          · by_cases hb3 : b ∈ A3
            · exact ⟨a, hmem_a, b, hmem_b, Or.inr (Or.inr (Or.inl ⟨mem_setInter.mpr ⟨ha1, ha3⟩, mem_setInter.mpr ⟨hb2, hb3⟩⟩))⟩
            · exact ⟨a, hmem_a, b, hmem_b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mem_setInter.mpr ⟨ha1, ha3⟩,
                mem_setDiff.mpr ⟨mem_setDiff.mpr ⟨hb2, hb1⟩, hb3⟩⟩))))⟩
        · -- a ∈ Q2, so b ∈ A2 and b ∈ A3 => b ∈ P2
          have hb2 : b ∈ A2 := by cases h2' with | inl h => exact absurd h ha2 | inr h => exact h
          have hb3 : b ∈ A3 := by cases h3' with | inl h => exact absurd h ha3 | inr h => exact h
          exact ⟨b, hmem_b, a, hmem_a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mem_setInter.mpr ⟨hb2, hb3⟩,
            mem_setDiff.mpr ⟨mem_setDiff.mpr ⟨ha1, ha2⟩, ha3⟩⟩))))⟩
        · -- a ∈ P2, so b ∈ A1
          have hb1 : b ∈ A1 := by cases h1' with | inl h => exact absurd h ha1 | inr h => exact h
          by_cases hb2 : b ∈ A2
          · exact ⟨b, hmem_b, a, hmem_a, Or.inr (Or.inl ⟨mem_setInter.mpr ⟨hb1, hb2⟩, mem_setInter.mpr ⟨ha2, ha3⟩⟩)⟩
          · by_cases hb3 : b ∈ A3
            · exact ⟨b, hmem_b, a, hmem_a, Or.inr (Or.inr (Or.inl ⟨mem_setInter.mpr ⟨hb1, hb3⟩, mem_setInter.mpr ⟨ha2, ha3⟩⟩))⟩
            · exact ⟨a, hmem_a, b, hmem_b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mem_setInter.mpr ⟨ha2, ha3⟩,
                mem_setDiff.mpr ⟨mem_setDiff.mpr ⟨hb1, hb2⟩, hb3⟩⟩))))⟩
        · -- a ∈ Q1, so b ∈ A1 and b ∈ A3 => b ∈ P1
          have hb1 : b ∈ A1 := by cases h1' with | inl h => exact absurd h ha1 | inr h => exact h
          have hb3 : b ∈ A3 := by cases h3' with | inl h => exact absurd h ha3 | inr h => exact h
          exact ⟨b, hmem_b, a, hmem_a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mem_setInter.mpr ⟨hb1, hb3⟩,
            mem_setDiff.mpr ⟨mem_setDiff.mpr ⟨ha2, ha1⟩, ha3⟩⟩))))⟩
        · -- a ∈ Q0, so b ∈ A1 and b ∈ A2 => b ∈ P0
          have hb1 : b ∈ A1 := by cases h1' with | inl h => exact absurd h ha1 | inr h => exact h
          have hb2 : b ∈ A2 := by cases h2' with | inl h => exact absurd h ha2 | inr h => exact h
          exact ⟨b, hmem_b, a, hmem_a, Or.inr (Or.inr (Or.inr (Or.inl ⟨mem_setInter.mpr ⟨hb1, hb2⟩,
            mem_setDiff.mpr ⟨mem_setDiff.mpr ⟨ha3, ha1⟩, ha2⟩⟩)))⟩
        · -- a misses all 3, so b hits all 3, contradicting GoodTriple
          have hb1 : b ∈ A1 := by cases h1' with | inl h => exact absurd h ha1 | inr h => exact h
          have hb2 : b ∈ A2 := by cases h2' with | inl h => exact absurd h ha2 | inr h => exact h
          have hb3 : b ∈ A3 := by cases h3' with | inl h => exact absurd h ha3 | inr h => exact h
          exact absurd hb3 (hgt b hb1 hb2)

/-! ## Section 3: Minimum-Intersection Anchor Triple for `r = 8`, `α = 14/17` -/


/-! ## Section 3: General Two-Attempt Restart Anchor (`Low ∨ High`) -/

/-- Low-branch intersection polytope for slope `an / ad` and restart threshold `hn / hd`. -/
def LowPoly (an ad hn hd x y z k : Nat) : Prop :=
  x ≤ y ∧ y ≤ z ∧ ad * x ≤ (ad - an) * k ∧ hd * z ≤ hn * k ∧ y + z ≤ k

/-- High-branch intersection polytope after restarting on the large pair `z`. -/
def HighPoly (an ad hn hd x y z k : Nat) : Prop :=
  x ≤ y ∧ y ≤ z ∧ hn * k ≤ hd * z ∧ 2 * ad * z ≤ (2 * ad - an) * k ∧
  ad * (2 * y + z) ≤ (2 * ad - an) * k ∧ y + z ≤ k

/-- Under `(⌊an*k/ad⌋ + 2)`-avoidability, some pair of edges meets in at most `⌊(ad - an)*k/ad⌋` vertices. -/
theorem exists_small_inter_gen {V : Type u} [DecidableEq V] {H : List V → Prop}
    {an ad k : Nat} (han : an < ad) (hU : Uniform H k) (hAv : Avoidable H (an * k / ad + 2)) :
    ∃ A B : List V, H A ∧ H B ∧ ad * (setInter A B).length ≤ (ad - an) * k := by
  have had : 0 < ad := by omega
  rcases hAv [] (Nat.zero_le _) with ⟨A, hHA, _⟩
  rcases hU A hHA with ⟨hndA, hlenA⟩
  let m := an * k / ad + 2
  let t := natMin k m
  let S := A.take t
  have hSlen : S.length ≤ m := by
    dsimp only [S, t]; rw [List.length_take, hlenA]; unfold natMin; split <;> omega
  rcases hAv S hSlen with ⟨B, hHB, hBmiss⟩
  refine ⟨A, B, hHA, hHB, ?_⟩
  have hsub : ∀ v, v ∈ setInter A B → v ∈ A.drop t := by
    intro v hv
    rcases mem_setInter.mp hv with ⟨hvA, hvB⟩
    have hvnotS : v ∉ S := fun hvs => hBmiss v hvs hvB
    have hsplit : A = A.take t ++ A.drop t := (List.take_append_drop t A).symm
    rw [hsplit] at hvA
    cases List.mem_append.mp hvA with
    | inl h1 => exact absurd h1 hvnotS
    | inr h2 => exact h2
  have hle : (setInter A B).length ≤ (A.drop t).length :=
    nodup_length_le_of_subset (nodup_setInter hndA) hsub
  have hdrop : (A.drop t).length = k - t := by rw [List.length_drop, hlenA]
  have hkt : ad * (k - t) ≤ (ad - an) * k := by
    dsimp only [t, m]; unfold natMin; split
    · simp
    · rename_i hlt
      have hdiv : an * k < (an * k / ad + 1) * ad := div_lt_succ_mul had
      have h1 : ad * k = an * k + (ad - an) * k := by
        have := Nat.add_mul an (ad - an) k
        rw [Nat.add_sub_of_le (Nat.le_of_lt han)] at this
        exact this
      have h2 : ad * (k - (an * k / ad + 2)) + ad * (an * k / ad + 2) = ad * k := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h3 : (an * k / ad + 1) * ad ≤ ad * (an * k / ad + 2) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left ad (by omega)
      omega
  exact Nat.le_trans (Nat.mul_le_mul_left ad (hdrop ▸ hle)) hkt

/-- Well-ordering on `Nat`. -/
theorem nat_exists_min (P : Nat → Prop) :
    ∀ n, P n → ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hPn
    by_cases hlt : ∃ y, y < n ∧ P y
    · rcases hlt with ⟨y, hyn, hPy⟩; exact ih y hyn hPy
    · refine ⟨n, hPn, ?_⟩
      intro y hPy
      apply Classical.byContradiction
      intro hnot; exact hlt ⟨y, by omega, hPy⟩

/-- Exact arithmetic bounds for the private-vertex avoidance step (`a = an/ad ∈ [2/3, 1)`). -/
theorem seed_step_arith {an ad k s : Nat} (han : an < ad) (h23 : 2 * ad ≤ 3 * an)
    (hs : 2 * ad * s ≤ (2 * ad - an) * k) :
    let w := ceilDiv (an * k - ad * s) (2 * ad)
    s + w ≤ k ∧ s + 2 * w ≤ an * k / ad + 2 ∧
    ad * (2 * (k - s - w) + s) ≤ (2 * ad - an) * k := by
  have had : 0 < ad := by omega
  have h2ad : 0 < 2 * ad := by omega
  have hs_le_ak : ad * s ≤ an * k := by
    have h1 : 2 * (ad * s) ≤ (2 * ad - an) * k := by
      have : 2 * (ad * s) = 2 * ad * s := (Nat.mul_assoc 2 ad s).symm
      omega
    have h2 : (2 * ad - an) * k ≤ (2 * an) * k := Nat.mul_le_mul_right k (by omega)
    have h3 : (2 * an) * k = 2 * (an * k) := Nat.mul_assoc 2 an k
    omega
  have hs_le_k : s ≤ k := by
    have : ad * s ≤ ad * k := Nat.le_trans hs_le_ak (Nat.mul_le_mul_right k (Nat.le_of_lt han))
    exact le_of_mul_le_mul_pos_left had this
  dsimp only
  let w := ceilDiv (an * k - ad * s) (2 * ad)
  have hw_lo : an * k - ad * s ≤ w * (2 * ad) := le_ceilDiv_mul h2ad
  have hw_hi : w * (2 * ad) < (an * k - ad * s) + 2 * ad := ceilDiv_mul_lt h2ad
  have hw_mul : w * (2 * ad) = ad * (2 * w) := by
    calc w * (2 * ad) = 2 * ad * w := Nat.mul_comm _ _
      _ = ad * 2 * w := by rw [Nat.mul_comm 2 ad]
      _ = ad * (2 * w) := Nat.mul_assoc ad 2 w
  have hsw_le_k : s + w ≤ k := by
    have h_ceil : w ≤ k - s := by
      have h1 : an * k - ad * s ≤ (k - s) * (2 * ad) := by
        have hks : (k - s) * (2 * ad) + s * (2 * ad) = k * (2 * ad) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hs_le_k]
        have hs2 : s * (2 * ad) = 2 * ad * s := Nat.mul_comm _ _
        have hk2 : k * (2 * ad) = (2 * ad - an) * k + an * k := by
          have : (2 * ad - an) + an = 2 * ad := by omega
          calc k * (2 * ad) = 2 * ad * k := Nat.mul_comm _ _
            _ = ((2 * ad - an) + an) * k := by rw [this]
            _ = (2 * ad - an) * k + an * k := Nat.add_mul _ _ _
        omega
      -- w = ceilDiv (an*k - ad*s) (2*ad) <= k - s follows from (w - 1)*(2*ad) < an*k - ad*s <= (k - s)*(2*ad)
      apply Classical.byContradiction
      intro hnot
      have hge : k - s + 1 ≤ w := by omega
      have hlt : (k - s + 1) * (2 * ad) < (an * k - ad * s) + 2 * ad :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 * ad) hge) hw_hi
      rw [Nat.add_mul, Nat.one_mul] at hlt
      omega
    omega
  have hsw_le_m : s + 2 * w ≤ an * k / ad + 2 := by
    have h1 : ad * (s + 2 * w) < ad * (an * k / ad + 3) := by
      have hdiv : an * k < (an * k / ad + 1) * ad := div_lt_succ_mul had
      have hmul1 : ad * (s + 2 * w) = ad * s + ad * (2 * w) := Nat.mul_add ad s (2 * w)
      have hmul2 : ad * (an * k / ad + 3) = (an * k / ad + 1) * ad + 2 * ad := by
        calc ad * (an * k / ad + 3) = (an * k / ad + 3) * ad := Nat.mul_comm _ _
          _ = (an * k / ad + 1 + 2) * ad := rfl
          _ = (an * k / ad + 1) * ad + 2 * ad := Nat.add_mul _ _ _
      rw [hmul1, hmul2]
      have h_sub : ad * (2 * w) < an * k - ad * s + 2 * ad := hw_mul ▸ hw_hi
      omega
    have hle2 : s + 2 * w < an * k / ad + 3 := by
      apply Classical.byContradiction
      intro hnot
      have hge : an * k / ad + 3 ≤ s + 2 * w := by omega
      have := Nat.mul_le_mul_left ad hge
      omega
    omega
  have hnew : ad * (2 * (k - s - w) + s) ≤ (2 * ad - an) * k := by
    have h1 : 2 * (k - s - w) + s + (s + 2 * w) = 2 * k := by omega
    have h2 : ad * (2 * (k - s - w) + s) + ad * (s + 2 * w) = ad * (2 * k) := by
      rw [← Nat.mul_add, h1]
    have h3 : ad * (2 * k) = (2 * ad - an) * k + an * k := by
      have : (2 * ad - an) + an = 2 * ad := by omega
      calc ad * (2 * k) = 2 * ad * k := by rw [← Nat.mul_assoc, Nat.mul_comm ad 2]
        _ = ((2 * ad - an) + an) * k := by rw [this]
        _ = (2 * ad - an) * k + an * k := Nat.add_mul _ _ _
    have h4 : an * k ≤ ad * (s + 2 * w) := by
      rw [Nat.mul_add]
      have : an * k - ad * s ≤ ad * (2 * w) := hw_mul ▸ hw_lo
      omega
    omega
  exact ⟨hsw_le_k, hsw_le_m, hnew⟩

/-- Given any pair `(A, B)` of edges with `2 * ad * |A ∩ B| ≤ (2 * ad - an) * k`, avoid `A ∩ B`
plus `w` private vertices on each side to obtain a third edge `C` disjoint from `A ∩ B`. -/
theorem third_anchor_of_pair {V : Type u} [DecidableEq V] {H : List V → Prop}
    {an ad k : Nat} (han : an < ad) (h23 : 2 * ad ≤ 3 * an)
    (hU : Uniform H k) (hAv : Avoidable H (an * k / ad + 2))
    {A B : List V} (hHA : H A) (hHB : H B)
    (hs : 2 * ad * (setInter A B).length ≤ (2 * ad - an) * k) :
    ∃ C : List V, H C ∧ GoodTriple A B C ∧
      ad * (2 * (setInter A C).length + (setInter A B).length) ≤ (2 * ad - an) * k ∧
      ad * (2 * (setInter B C).length + (setInter A B).length) ≤ (2 * ad - an) * k := by
  rcases hU A hHA with ⟨hndA, hlenA⟩
  rcases hU B hHB with ⟨hndB, hlenB⟩
  let s := (setInter A B).length
  let w := ceilDiv (an * k - ad * s) (2 * ad)
  have hArith := seed_step_arith han h23 hs
  dsimp only at hArith
  rcases hArith with ⟨hsw_le_k, hsw_le_m, hnew⟩
  let P0 := setInter A B
  let DA := setDiff A B
  let DB := setDiff B A
  have hDAlen : s + DA.length = k := by
    have h := length_setInter_add_setDiff A B
    dsimp only [s, DA]; omega
  have hDBlen : s + DB.length = k := by
    have h := length_setInter_add_setDiff B A
    have hc := length_setInter_comm hndA hndB
    dsimp only [s, DB]; omega
  let WA := DA.take w
  let WB := DB.take w
  let U := P0 ++ WA ++ WB
  have hUlen : U.length ≤ an * k / ad + 2 := by
    dsimp only [U, P0, WA, WB]
    rw [List.length_append, List.length_append, List.length_take, List.length_take]
    dsimp only [s, w] at *
    omega
  rcases hAv U hUlen with ⟨C, hHC, hCmiss⟩
  have hgtAB : GoodTriple A B C := by
    intro v hvA hvB hvC
    have hvP0 : v ∈ P0 := mem_setInter.mpr ⟨hvA, hvB⟩
    have hvU : v ∈ U := List.mem_append_left WB (List.mem_append_left WA hvP0)
    exact hCmiss v hvU hvC
  have hAC_le : (setInter A C).length ≤ k - s - w := by
    have hsub : ∀ v, v ∈ setInter A C → v ∈ DA.drop w := by
      intro v hv
      rcases mem_setInter.mp hv with ⟨hvA, hvC⟩
      have hnB : v ∉ B := fun hvB => hgtAB v hvA hvB hvC
      have hvDA : v ∈ DA := mem_setDiff.mpr ⟨hvA, hnB⟩
      have hnWA : v ∉ WA := fun hvWA =>
        hCmiss v (List.mem_append_left WB (List.mem_append_right P0 hvWA)) hvC
      have hsp : DA = DA.take w ++ DA.drop w := (List.take_append_drop w DA).symm
      rw [hsp] at hvDA
      cases List.mem_append.mp hvDA with
      | inl h1 => exact absurd h1 hnWA
      | inr h2 => exact h2
    have hle := nodup_length_le_of_subset (nodup_setInter hndA) hsub
    rw [List.length_drop] at hle
    omega
  have hBC_le : (setInter B C).length ≤ k - s - w := by
    have hsub : ∀ v, v ∈ setInter B C → v ∈ DB.drop w := by
      intro v hv
      rcases mem_setInter.mp hv with ⟨hvB, hvC⟩
      have hnA : v ∉ A := fun hvA => hgtAB v hvA hvB hvC
      have hvDB : v ∈ DB := mem_setDiff.mpr ⟨hvB, hnA⟩
      have hnWB : v ∉ WB := fun hvWB =>
        hCmiss v (List.mem_append_right (P0 ++ WA) hvWB) hvC
      have hsp : DB = DB.take w ++ DB.drop w := (List.take_append_drop w DB).symm
      rw [hsp] at hvDB
      cases List.mem_append.mp hvDB with
      | inl h1 => exact absurd h1 hnWB
      | inr h2 => exact h2
    have hle := nodup_length_le_of_subset (nodup_setInter hndB) hsub
    rw [List.length_drop] at hle
    omega
  refine ⟨C, hHC, hgtAB, ?_, ?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_left ad (by dsimp only [s, w] at *; omega)) hnew
  · exact Nat.le_trans (Nat.mul_le_mul_left ad (by dsimp only [s, w] at *; omega)) hnew

/-- Two-attempt restart anchor: under `(⌊an*k/ad⌋ + 2)`-avoidability with `3*h ≥ 2 - a`,
there exists a good triple `(A, B, C)` whose intersection sizes `(x, y, z)` lie in `LowPoly` or `HighPoly`. -/
theorem exists_restart_good_triple {V : Type u} [DecidableEq V] {H : List V → Prop}
    {an ad hn hd k : Nat} (han : an < ad) (h23 : 2 * ad ≤ 3 * an) (hhd : 0 < hd)
    (h3h : (2 * ad - an) * hd ≤ 3 * hn * ad)
    (hU : Uniform H k) (hAv : Avoidable H (an * k / ad + 2)) :
    ∃ A B C : List V, H A ∧ H B ∧ H C ∧ GoodTriple A B C ∧
      (LowPoly an ad hn hd (atomP0 A B C).length (atomP1 A B C).length (atomP2 A B C).length k ∨
       HighPoly an ad hn hd (atomP0 A B C).length (atomP1 A B C).length (atomP2 A B C).length k) := by
  have had : 0 < ad := by omega
  rcases exists_small_inter_gen han hU hAv with ⟨A0, B0, hHA0, hHB0, _⟩
  let P : Nat → Prop := fun x => ∃ A B : List V, H A ∧ H B ∧ (setInter A B).length = x
  rcases nat_exists_min P (setInter A0 B0).length ⟨A0, B0, hHA0, hHB0, rfl⟩ with
    ⟨s, ⟨A, B, hHA, hHB, hsEq⟩, hsmin⟩
  have hs_small : ad * s ≤ (ad - an) * k := by
    rcases exists_small_inter_gen han hU hAv with ⟨A1, B1, hHA1, hHB1, hsm1⟩
    have hle1 := hsmin (setInter A1 B1).length ⟨A1, B1, hHA1, hHB1, rfl⟩
    exact Nat.le_trans (Nat.mul_le_mul_left ad hle1) hsm1
  have hs_half : 2 * ad * (setInter A B).length ≤ (2 * ad - an) * k := by
    rw [hsEq]
    have h1 : 2 * (ad * s) ≤ 2 * ((ad - an) * k) := Nat.mul_le_mul_left 2 hs_small
    have h2 : 2 * (ad * s) = 2 * ad * s := (Nat.mul_assoc 2 ad s).symm
    have h3 : 2 * ((ad - an) * k) = (2 * (ad - an)) * k := (Nat.mul_assoc 2 (ad - an) k).symm
    have h4 : (2 * (ad - an)) * k ≤ (2 * ad - an) * k := Nat.mul_le_mul_right k (by omega)
    omega
  rcases third_anchor_of_pair han h23 hU hAv hHA hHB hs_half with ⟨C, hHC, hgtAB, hAC, hBC⟩
  rcases hU A hHA with ⟨hndA, hlenA⟩
  rcases hU B hHB with ⟨hndB, hlenB⟩
  rcases hU C hHC with ⟨hndC, hlenC⟩
  have hs_le_AC : s ≤ (setInter A C).length := hsmin _ ⟨A, C, hHA, hHC, rfl⟩
  have hs_le_BC : s ≤ (setInter B C).length := hsmin _ ⟨B, C, hHB, hHC, rfl⟩
  have hFirst : ∃ X Y Z : List V, H X ∧ H Y ∧ H Z ∧ GoodTriple X Y Z ∧
      (setInter X Y).length ≤ (setInter X Z).length ∧
      (setInter X Z).length ≤ (setInter Y Z).length ∧
      ad * (setInter X Y).length ≤ (ad - an) * k ∧
      2 * ad * (setInter Y Z).length ≤ (2 * ad - an) * k := by
    by_cases hord : (setInter A C).length ≤ (setInter B C).length
    · refine ⟨A, B, C, hHA, hHB, hHC, hgtAB, by omega, hord, by rw [hsEq]; exact hs_small, ?_⟩
      have : 2 * ad * (setInter B C).length ≤ ad * (2 * (setInter B C).length + (setInter A B).length) := by
        rw [Nat.mul_add]
        have : 2 * ad * (setInter B C).length = ad * (2 * (setInter B C).length) := by
          rw [Nat.mul_comm 2 ad, Nat.mul_assoc]
        omega
      exact Nat.le_trans this hBC
    · have hgtBA : GoodTriple B A C := fun v hvB hvA hvC => hgtAB v hvA hvB hvC
      have hcomm : (setInter B A).length = (setInter A B).length := length_setInter_comm hndB hndA
      refine ⟨B, A, C, hHB, hHA, hHC, hgtBA, by omega, by omega, by rw [hcomm, hsEq]; exact hs_small, ?_⟩
      have : 2 * ad * (setInter A C).length ≤ ad * (2 * (setInter A C).length + (setInter A B).length) := by
        rw [Nat.mul_add]
        have : 2 * ad * (setInter A C).length = ad * (2 * (setInter A C).length) := by
          rw [Nat.mul_comm 2 ad, Nat.mul_assoc]
        omega
      exact Nat.le_trans this hAC
  rcases hFirst with ⟨X, Y, Z, hHX, hHY, hHZ, hgtXYZ, hxy, hyz, hx_sm, hz_half⟩
  rcases hU X hHX with ⟨hndX, hlenX⟩
  rcases hU Y hHY with ⟨hndY, hlenY⟩
  rcases hU Z hHZ with ⟨hndZ, hlenZ⟩
  by_cases hlow : hd * (setInter Y Z).length ≤ hn * k
  · refine ⟨X, Y, Z, hHX, hHY, hHZ, hgtXYZ, Or.inl ?_⟩
    have hsumZ := atom_sum_A3 hndX hndY hndZ hgtXYZ
    unfold LowPoly atomP0 atomP1 atomP2 at *
    exact ⟨hxy, hyz, hx_sm, hlow, by omega⟩
  · have hhi_z : hn * k ≤ hd * (setInter Y Z).length := by omega
    rcases third_anchor_of_pair han h23 hU hAv hHY hHZ hz_half with ⟨W, hHW, hgtYZW, hYW, hZW⟩
    rcases hU W hHW with ⟨hndW, hlenW⟩
    let z := (setInter Y Z).length
    have hle_z : ∀ u, ad * (2 * u + z) ≤ (2 * ad - an) * k → u ≤ z := by
      intro u hu
      have h1 : (2 * ad - an) * k * hd ≤ 3 * hn * ad * k := by
        have : (2 * ad - an) * k * hd = (2 * ad - an) * hd * k := Nat.mul_right_comm _ _ _
        rw [this]
        exact Nat.mul_le_mul_right k h3h
      have h2 : 3 * hn * ad * k ≤ 3 * ad * (hd * z) := by
        have h_lhs : 3 * hn * ad * k = 3 * ad * (hn * k) := by
          calc 3 * hn * ad * k = 3 * ad * hn * k := by rw [Nat.mul_right_comm 3 hn ad]
            _ = 3 * ad * (hn * k) := Nat.mul_assoc _ _ _
        rw [h_lhs]
        exact Nat.mul_le_mul_left (3 * ad) hhi_z
      have h3 : ad * (2 * u + z) * hd ≤ 3 * ad * (hd * z) :=
        Nat.le_trans (Nat.mul_le_mul_right hd hu) (Nat.le_trans h1 h2)
      have h4 : (ad * hd) * (2 * u + z) ≤ (ad * hd) * (3 * z) := by
        have hl : (ad * hd) * (2 * u + z) = ad * (2 * u + z) * hd := by
          calc (ad * hd) * (2 * u + z) = ad * (hd * (2 * u + z)) := Nat.mul_assoc _ _ _
            _ = ad * ((2 * u + z) * hd) := by rw [Nat.mul_comm hd (2 * u + z)]
            _ = ad * (2 * u + z) * hd := (Nat.mul_assoc _ _ _).symm
        have hr : (ad * hd) * (3 * z) = 3 * ad * (hd * z) := by
          calc (ad * hd) * (3 * z) = ad * (hd * (3 * z)) := Nat.mul_assoc _ _ _
            _ = ad * (3 * (hd * z)) := by rw [Nat.mul_left_comm hd 3 z]
            _ = (ad * 3) * (hd * z) := (Nat.mul_assoc _ _ _).symm
            _ = 3 * ad * (hd * z) := by rw [Nat.mul_comm ad 3]
        omega
      have h5 : 2 * u + z ≤ 3 * z := le_of_mul_le_mul_pos_left (Nat.mul_pos had hhd) h4
      omega
    have hYW_le_z : (setInter Y W).length ≤ z := hle_z _ hYW
    have hZW_le_z : (setInter Z W).length ≤ z := hle_z _ hZW
    have hWY_eq : (setInter W Y).length = (setInter Y W).length := length_setInter_comm hndW hndY
    have hWZ_eq : (setInter W Z).length = (setInter Z W).length := length_setInter_comm hndW hndZ
    by_cases hord2 : (setInter W Y).length ≤ (setInter W Z).length
    · have hgtWYZ : GoodTriple W Y Z := fun v hvW hvY hvZ => hgtYZW v hvY hvZ hvW
      refine ⟨W, Y, Z, hHW, hHY, hHZ, hgtWYZ, Or.inr ?_⟩
      have hsumZ := atom_sum_A3 hndW hndY hndZ hgtWYZ
      unfold HighPoly atomP0 atomP1 atomP2 at *
      exact ⟨hord2, by dsimp only [z] at *; omega, hhi_z, hz_half, by rw [hWZ_eq]; exact hZW, by omega⟩
    · have hgtWZY : GoodTriple W Z Y := fun v hvW hvZ hvY => hgtYZW v hvY hvZ hvW
      have hZY_eq : (setInter Z Y).length = z := length_setInter_comm hndZ hndY
      refine ⟨W, Z, Y, hHW, hHZ, hHY, hgtWZY, Or.inr ?_⟩
      have hsumY := atom_sum_A3 hndW hndZ hndY hgtWZY
      unfold HighPoly atomP0 atomP1 atomP2 at *
      exact ⟨by omega, by dsimp only [z] at *; omega, by rw [hZY_eq]; exact hhi_z, by rw [hZY_eq]; exact hz_half,
             by rw [hWY_eq, hZY_eq]; exact hYW, by omega⟩

/-! ## Section 4: Generalized `B`-Bin Typed-Mask Contradiction (`PropR H (B + 3)`) -/

def bitSet (m j : Nat) : Bool := (m >>> j) &&& 1 == 1

def splitPieces {V : Type u} : List V → List Nat → List (List V)
  | _, [] => []
  | L, n :: ns => L.take n :: splitPieces (L.drop n) ns

def sumNat : List Nat → Nat
  | [] => 0
  | n :: ns => n + sumNat ns

theorem length_splitPieces {V : Type u} :
    ∀ (L : List V) (szs : List Nat), (splitPieces L szs).length = szs.length
  | _, [] => rfl
  | L, _ :: ns => by simp [splitPieces, length_splitPieces (L.drop _) ns]

theorem splitPieces_lengths {V : Type u} :
    ∀ (L : List V) (szs : List Nat), sumNat szs = L.length →
      (splitPieces L szs).map List.length = szs
  | _, [], _ => rfl
  | L, n :: ns, h => by
    have hn : n ≤ L.length := by simp [sumNat] at h; omega
    have hdrop : sumNat ns = (L.drop n).length := by
      rw [List.length_drop]; simp [sumNat] at h; omega
    simp [splitPieces, List.length_take, Nat.min_eq_left hn, splitPieces_lengths (L.drop n) ns hdrop]

theorem mem_splitPieces_exists {V : Type u} :
    ∀ (L : List V) (szs : List Nat) {v : V}, sumNat szs = L.length → v ∈ L →
      ∃ i : Fin (splitPieces L szs).length, v ∈ (splitPieces L szs)[i]
  | L, [], v, hsum, hv => by
    simp [sumNat] at hsum
    cases L with
    | nil => cases hv
    | cons _ _ => simp at hsum
  | L, n :: ns, v, hsum, hv => by
    have hdrop : sumNat ns = (L.drop n).length := by
      rw [List.length_drop]; simp [sumNat] at hsum; omega
    cases mem_take_or_drop L n hv with
    | inl htake => exact ⟨⟨0, by simp [splitPieces]⟩, htake⟩
    | inr hdr =>
      rcases mem_splitPieces_exists (L.drop n) ns hdrop hdr with ⟨⟨i, hi⟩, hmem⟩
      exact ⟨⟨i + 1, by simp [splitPieces]; exact hi⟩, hmem⟩

def buildBin {V : Type u} (j : Nat) : List (List V × Nat) → List V
  | [] => []
  | (P, m) :: rest => if bitSet m j then P ++ buildBin j rest else buildBin j rest

def binLoad (j : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (sz, m) :: rest => if bitSet m j then sz + binLoad j rest else binLoad j rest

theorem length_buildBin {V : Type u} (j : Nat) :
    ∀ (pms : List (List V × Nat)),
      (buildBin j pms).length = binLoad j (pms.map fun pm => (pm.1.length, pm.2))
  | [] => rfl
  | (P, m) :: rest => by
    unfold buildBin binLoad
    cases h : bitSet m j
    · simp [h, length_buildBin j rest]
    · simp [h, List.length_append, length_buildBin j rest]

theorem mem_buildBin_of_mem {V : Type u} (j : Nat) :
    ∀ {pms : List (List V × Nat)} {P : List V} {m : Nat} {v : V},
      (P, m) ∈ pms → bitSet m j = true → v ∈ P → v ∈ buildBin j pms
  | [], _, _, _, hmem, _, _ => by cases hmem
  | (P', m') :: rest, P, m, v, hmem, hbit, hv => by
    unfold buildBin
    cases hmem with
    | head => rw [hbit]; exact List.mem_append_left _ hv
    | tail _ htail =>
      have ih := mem_buildBin_of_mem j htail hbit hv
      cases bitSet m' j
      · exact ih
      · exact List.mem_append_right _ ih

def masksIntersectB (B m1 m2 : Nat) : Bool :=
  match B with
  | 0 => false
  | b + 1 => (bitSet m1 b && bitSet m2 b) || masksIntersectB b m1 m2

theorem exists_bit_of_masksIntersectB :
    ∀ {B m1 m2 : Nat}, masksIntersectB B m1 m2 = true →
      ∃ j : Nat, j < B ∧ bitSet m1 j = true ∧ bitSet m2 j = true
  | 0, _, _, h => by simp [masksIntersectB] at h
  | b + 1, m1, m2, h => by
    unfold masksIntersectB at h
    cases hb : (bitSet m1 b && bitSet m2 b)
    · rw [hb] at h; simp at h
      rcases exists_bit_of_masksIntersectB h with ⟨j, hj, h1, h2⟩
      exact ⟨j, by omega, h1, h2⟩
    · simp at hb
      exact ⟨b, by omega, hb.1, hb.2⟩

def allPairsCoverB (B : Nat) (ms1 ms2 : List Nat) : Bool :=
  ms1.all fun m1 => ms2.all fun m2 => masksIntersectB B m1 m2

theorem masksIntersectB_of_allPairsCoverB {B : Nat} {ms1 ms2 : List Nat}
    (h : allPairsCoverB B ms1 ms2 = true) {m1 m2 : Nat} (h1 : m1 ∈ ms1) (h2 : m2 ∈ ms2) :
    masksIntersectB B m1 m2 = true := by
  unfold allPairsCoverB at h
  have ha := List.all_eq_true.mp h m1 h1
  exact List.all_eq_true.mp ha m2 h2

theorem mem_zip_of_get {V : Type u} {ps : List (List V)} {ms : List Nat}
    (hlen : ps.length = ms.length) (i : Fin ps.length) :
    (ps[i], ms[i.val]'(hlen ▸ i.isLt)) ∈ ps.zip ms := by
  induction ps generalizing ms with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    cases ms with
    | nil => simp at hlen
    | cons m ms =>
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => exact List.Mem.head _
      | succ i =>
        have hlen' : ps.length = ms.length := by simp at hlen; exact hlen
        exact List.Mem.tail _ (ih hlen' ⟨i, by simp at hi; omega⟩)

theorem map_length_zip_splitPieces {V : Type u} (L : List V) (szs ms : List Nat)
    (hsum : sumNat szs = L.length) :
    ((splitPieces L szs).zip ms).map (fun pm => (pm.1.length, pm.2)) = szs.zip ms := by
  have h1 : (splitPieces L szs).map List.length = szs := splitPieces_lengths L szs hsum
  have haux : ∀ (ps : List (List V)) (ms : List Nat),
      (ps.zip ms).map (fun pm => (pm.1.length, pm.2)) = (ps.map List.length).zip ms := by
    intro ps
    induction ps with
    | nil => intro ms; cases ms <;> rfl
    | cons p ps ih =>
      intro ms
      cases ms with
      | nil => rfl
      | cons m ms =>
        change (p.length, m) :: (ps.zip ms).map (fun pm => (pm.1.length, pm.2)) =
               (p.length, m) :: (ps.map List.length).zip ms
        rw [ih ms]
  rw [haux, h1]

theorem eq_or_eq_of_mem_len_le2 {V : Type u} {T : List V} {u v w : V}
    (hlen : T.length ≤ 2) (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) (hw : w ∈ T) :
    w = u ∨ w = v := by
  cases T with
  | nil => cases hu
  | cons a rest =>
    cases rest with
    | nil =>
      have h1 : u = a := by cases hu; rfl; rename_i h; cases h
      have h2 : v = a := by cases hv; rfl; rename_i h; cases h
      exact absurd (h1.trans h2.symm) huv
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        have h1 : u = a ∨ u = b := by
          cases hu with | head => exact Or.inl rfl | tail _ h => cases h with | head => exact Or.inr rfl | tail _ h => cases h
        have h2 : v = a ∨ v = b := by
          cases hv with | head => exact Or.inl rfl | tail _ h => cases h with | head => exact Or.inr rfl | tail _ h => cases h
        have h3 : w = a ∨ w = b := by
          cases hw with | head => exact Or.inl rfl | tail _ h => cases h with | head => exact Or.inr rfl | tail _ h => cases h
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl huv
        · exact h3
        · exact h3.symm
        · exact absurd rfl huv
      | cons _ _ => simp at hlen

theorem exists_avoiding_edges_bins {V : Type u} {H : List V → Prop} {m : Nat}
    (hAv : Avoidable H m) (binOf : Nat → List V) :
    ∀ n : Nat, (∀ j, j < n → (binOf j).length ≤ m) →
      ∃ Es : List (List V), Es.length = n ∧ (∀ E, E ∈ Es → H E) ∧
        ∀ j, j < n → ∃ E, E ∈ Es ∧ ∀ v, v ∈ binOf j → v ∉ E := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨[], rfl, fun _ h => False.elim (by cases h), fun _ hj => False.elim (by omega)⟩
  | succ n ih =>
    intro hlen
    rcases ih (fun j hj => hlen j (by omega)) with ⟨Es, hEsLen, hEsH, hEsMiss⟩
    rcases hAv (binOf n) (hlen n (by omega)) with ⟨En, hHEn, hEnMiss⟩
    refine ⟨En :: Es, by simp [hEsLen], ?_, ?_⟩
    · intro E hE
      cases hE with
      | head => exact hHEn
      | tail _ h => exact hEsH E h
    · intro j hj
      by_cases hjn : j = n
      · subst hjn; exact ⟨En, List.Mem.head _, hEnMiss⟩
      · rcases hEsMiss j (by omega) with ⟨E, hE, hEm⟩
        exact ⟨E, List.Mem.tail _ hE, hEm⟩

/-- **Unified `B`-Bin Contradiction:** works for any `B : Nat` (`B = 5, 6, 7` for `r = 8, 9, 10`). -/
theorem bins_contradiction {V : Type u} [DecidableEq V] {H : List V → Prop} {B m : Nat}
    (hP : PropR H (B + 3)) (hAv : Avoidable H m)
    {A1 A2 A3 : List V} (hH1 : H A1) (hH2 : H A2) (hH3 : H A3) (hgt : GoodTriple A1 A2 A3)
    (mP0 mP1 mP2 mQ0 mQ1 mQ2 : List Nat)
    (sP0 sP1 sP2 sQ0 sQ1 sQ2 : List Nat)
    (hlP0 : sP0.length = mP0.length) (hlP1 : sP1.length = mP1.length)
    (hlP2 : sP2.length = mP2.length) (hlQ0 : sQ0.length = mQ0.length)
    (hlQ1 : sQ1.length = mQ1.length) (hlQ2 : sQ2.length = mQ2.length)
    (hsP0 : sumNat sP0 = (atomP0 A1 A2 A3).length)
    (hsP1 : sumNat sP1 = (atomP1 A1 A2 A3).length)
    (hsP2 : sumNat sP2 = (atomP2 A1 A2 A3).length)
    (hsQ0 : sumNat sQ0 = (atomQ0 A1 A2 A3).length)
    (hsQ1 : sumNat sQ1 = (atomQ1 A1 A2 A3).length)
    (hsQ2 : sumNat sQ2 = (atomQ2 A1 A2 A3).length)
    (hc01 : allPairsCoverB B mP0 mP1 = true) (hc02 : allPairsCoverB B mP0 mP2 = true)
    (hc12 : allPairsCoverB B mP1 mP2 = true) (hc03 : allPairsCoverB B mP0 mQ0 = true)
    (hc14 : allPairsCoverB B mP1 mQ1 = true) (hc25 : allPairsCoverB B mP2 mQ2 = true)
    (hLoads : ∀ j, j < B →
      binLoad j (sP0.zip mP0 ++ sP1.zip mP1 ++ sP2.zip mP2 ++
                 sQ0.zip mQ0 ++ sQ1.zip mQ1 ++ sQ2.zip mQ2) ≤ m) :
    False := by
  let psP0 := splitPieces (atomP0 A1 A2 A3) sP0
  let psP1 := splitPieces (atomP1 A1 A2 A3) sP1
  let psP2 := splitPieces (atomP2 A1 A2 A3) sP2
  let psQ0 := splitPieces (atomQ0 A1 A2 A3) sQ0
  let psQ1 := splitPieces (atomQ1 A1 A2 A3) sQ1
  let psQ2 := splitPieces (atomQ2 A1 A2 A3) sQ2
  let allPMs : List (List V × Nat) :=
    psP0.zip mP0 ++ psP1.zip mP1 ++ psP2.zip mP2 ++
    psQ0.zip mQ0 ++ psQ1.zip mQ1 ++ psQ2.zip mQ2
  have hMap : allPMs.map (fun pm => (pm.1.length, pm.2)) =
      sP0.zip mP0 ++ sP1.zip mP1 ++ sP2.zip mP2 ++
      sQ0.zip mQ0 ++ sQ1.zip mQ1 ++ sQ2.zip mQ2 := by
    dsimp only [allPMs, psP0, psP1, psP2, psQ0, psQ1, psQ2]
    simp only [List.map_append,
      map_length_zip_splitPieces (atomP0 A1 A2 A3) sP0 mP0 hsP0,
      map_length_zip_splitPieces (atomP1 A1 A2 A3) sP1 mP1 hsP1,
      map_length_zip_splitPieces (atomP2 A1 A2 A3) sP2 mP2 hsP2,
      map_length_zip_splitPieces (atomQ0 A1 A2 A3) sQ0 mQ0 hsQ0,
      map_length_zip_splitPieces (atomQ1 A1 A2 A3) sQ1 mQ1 hsQ1,
      map_length_zip_splitPieces (atomQ2 A1 A2 A3) sQ2 mQ2 hsQ2]
  have hBinLen : ∀ j, j < B → (buildBin j allPMs).length ≤ m := by
    intro j hj
    rw [length_buildBin, hMap]
    exact hLoads j hj
  rcases exists_avoiding_edges_bins hAv (fun j => buildBin j allPMs) B hBinLen with
    ⟨Es, hEsLen, hEsH, hEsMiss⟩
  let F : List (List V) := A1 :: A2 :: A3 :: Es
  have hFlen : F.length ≤ B + 3 := by dsimp only [F]; simp [hEsLen]
  have hFmem : ∀ E, E ∈ F → H E := by
    intro E hE
    dsimp only [F] at hE
    cases hE with
    | head => exact hH1
    | tail _ hE =>
      cases hE with
      | head => exact hH2
      | tail _ hE =>
        cases hE with
        | head => exact hH3
        | tail _ hE => exact hEsH E hE
  rcases hP F hFlen hFmem with ⟨T, hTlen, hThit⟩
  have hhit1 : ∃ v ∈ T, v ∈ A1 := hThit A1 (List.Mem.head _)
  have hhit2 : ∃ v ∈ T, v ∈ A2 := hThit A2 (List.Mem.tail _ (List.Mem.head _))
  have hhit3 : ∃ v ∈ T, v ∈ A3 := hThit A3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  rcases goodTriple_two_transversal hgt hTlen hhit1 hhit2 hhit3 with ⟨u, huT, v, hvT, hpair⟩
  have hKill : u ≠ v → ∀ j, j < B → u ∈ buildBin j allPMs → v ∈ buildBin j allPMs → False := by
    intro hne j hj huB hvB
    rcases hEsMiss j hj with ⟨Ej, hEjEs, hEjMiss⟩
    have hEjF : Ej ∈ F := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hEjEs))
    rcases hThit Ej hEjF with ⟨w, hwT, hwEj⟩
    cases eq_or_eq_of_mem_len_le2 hTlen huT hvT hne hwT with
    | inl hwu => subst hwu; exact hEjMiss w huB hwEj
    | inr hwv => subst hwv; exact hEjMiss w hvB hwEj
  have hCellPair :
      ∀ (L1 L2 : List V) (s1 s2 m1 m2 : List Nat),
        s1.length = m1.length → s2.length = m2.length →
        sumNat s1 = L1.length → sumNat s2 = L2.length →
        (∀ x, x ∈ (splitPieces L1 s1).zip m1 → x ∈ allPMs) →
        (∀ x, x ∈ (splitPieces L2 s2).zip m2 → x ∈ allPMs) →
        allPairsCoverB B m1 m2 = true →
        u ∈ L1 → v ∈ L2 → u ≠ v → False := by
    intro L1 L2 s1 s2 m1 m2 hl1 hl2 hs1 hs2 hSub1 hSub2 hcov hu1 hv2 hne
    have hl1' : (splitPieces L1 s1).length = m1.length := (length_splitPieces L1 s1).trans hl1
    have hl2' : (splitPieces L2 s2).length = m2.length := (length_splitPieces L2 s2).trans hl2
    rcases mem_splitPieces_exists L1 s1 hs1 hu1 with ⟨i1, ha1⟩
    rcases mem_splitPieces_exists L2 s2 hs2 hv2 with ⟨i2, hb2⟩
    have hz1 := mem_zip_of_get hl1' i1
    have hz2 := mem_zip_of_get hl2' i2
    have hmi1 : m1[i1.val]'(hl1' ▸ i1.isLt) ∈ m1 := List.getElem_mem _
    have hmi2 : m2[i2.val]'(hl2' ▸ i2.isLt) ∈ m2 := List.getElem_mem _
    have hint := masksIntersectB_of_allPairsCoverB hcov hmi1 hmi2
    rcases exists_bit_of_masksIntersectB hint with ⟨j, hjB, hbit1, hbit2⟩
    exact hKill hne j hjB
      (mem_buildBin_of_mem j (hSub1 _ hz1) hbit1 ha1)
      (mem_buildBin_of_mem j (hSub2 _ hz2) hbit2 hb2)
  have subP0 : ∀ x, x ∈ psP0.zip mP0 → x ∈ allPMs := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hx))))
  have subP1 : ∀ x, x ∈ psP1.zip mP1 → x ∈ allPMs := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hx))))
  have subP2 : ∀ x, x ∈ psP2.zip mP2 → x ∈ allPMs := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hx)))
  have subQ0 : ∀ x, x ∈ psQ0.zip mQ0 → x ∈ allPMs := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  have subQ1 : ∀ x, x ∈ psQ1.zip mQ1 → x ∈ allPMs := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  have subQ2 : ∀ x, x ∈ psQ2.zip mQ2 → x ∈ allPMs := fun x hx =>
    List.mem_append_right _ hx
  rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hne : u ≠ v := fun heq => by subst heq; exact hgt u (mem_setInter.mp hu).1 (mem_setInter.mp hu).2 (mem_setInter.mp hv).2
    exact hCellPair _ _ sP0 sP1 mP0 mP1 hlP0 hlP1 hsP0 hsP1 subP0 subP1 hc01 hu hv hne
  · have hne : u ≠ v := fun heq => by subst heq; exact hgt u (mem_setInter.mp hu).1 (mem_setInter.mp hu).2 (mem_setInter.mp hv).2
    exact hCellPair _ _ sP0 sP2 mP0 mP2 hlP0 hlP2 hsP0 hsP2 subP0 subP2 hc02 hu hv hne
  · have hne : u ≠ v := fun heq => by subst heq; exact hgt u (mem_setInter.mp hu).1 (mem_setInter.mp hv).1 (mem_setInter.mp hu).2
    exact hCellPair _ _ sP1 sP2 mP1 mP2 hlP1 hlP2 hsP1 hsP2 subP1 subP2 hc12 hu hv hne
  · have hne : u ≠ v := fun heq => by subst heq; exact (mem_setDiff.mp hv).2 (mem_setInter.mp hu).2
    exact hCellPair _ _ sP0 sQ0 mP0 mQ0 hlP0 hlQ0 hsP0 hsQ0 subP0 subQ0 hc03 hu hv hne
  · have hne : u ≠ v := fun heq => by subst heq; exact (mem_setDiff.mp hv).2 (mem_setInter.mp hu).2
    exact hCellPair _ _ sP1 sQ1 mP1 mQ1 hlP1 hlQ1 hsP1 hsQ1 subP1 subQ1 hc14 hu hv hne
  · have hne : u ≠ v := fun heq => by subst heq; exact (mem_setDiff.mp hv).2 (mem_setInter.mp hu).2
    exact hCellPair _ _ sP2 sQ2 mP2 mQ2 hlP2 hlQ2 hsP2 hsQ2 subP2 subQ2 hc25 hu hv hne





/-! ## Section 5A: Pure-`Init` Integer Kernel & Support Reduction (`J ≤ g + B - 1`) -/

/-- Sum of `f i` for `i : Fin n`. -/
def finSumInt : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSumInt (fun i => f i.succ)

theorem finSumInt_zero : ∀ {n : Nat}, finSumInt (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by simp [finSumInt, finSumInt_zero]

theorem finSumInt_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [finSumInt, finSumInt_add]
    omega

theorem finSumInt_sub : ∀ {n : Nat} (f g : Fin n → Int),
    finSumInt (fun i => f i - g i) = finSumInt f - finSumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [finSumInt, finSumInt_sub]
    omega

theorem finSumInt_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    finSumInt (fun i => c * f i) = c * finSumInt f
  | 0, c, _ => by simp [finSumInt]
  | _ + 1, c, f => by
    simp only [finSumInt, finSumInt_mul_left, Int.mul_add]

theorem finSumInt_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → finSumInt f = finSumInt g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [finSumInt, h ⟨0, Nat.zero_lt_succ _⟩]
    rw [finSumInt_congr (fun i => h i.succ)]

/-- Skip index `j0 : Fin (n + 1)` when embedding `Fin n → Fin (n + 1)`. -/
def finSkip {n : Nat} (j0 : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : j.val < j0.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

theorem finSkip_ne {n : Nat} (j0 : Fin (n + 1)) (j : Fin n) : finSkip j0 j ≠ j0 := by
  unfold finSkip
  split <;> intro heq <;> have := congrArg Fin.val heq <;> simp at this <;> omega

/-- Splitting `finSumInt` at an arbitrary index `j0 : Fin (n + 1)`. -/
theorem finSumInt_split : ∀ {n : Nat} (j0 : Fin (n + 1)) (f : Fin (n + 1) → Int),
    finSumInt f = f j0 + finSumInt (fun j : Fin n => f (finSkip j0 j))
  | 0, j0, f => by
    have hj0 : j0 = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hj0
    simp [finSumInt]
  | n + 1, j0, f => by
    cases h0 : j0.val with
    | zero =>
      have hj0 : j0 = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext h0
      subst hj0
      simp only [finSumInt]
      congr 1
    | succ k =>
      let j0' : Fin (n + 1) := ⟨k, by omega⟩
      have hsub := finSumInt_split j0' (fun i : Fin (n + 1) => f i.succ)
      have hstep : finSumInt f = f ⟨0, Nat.zero_lt_succ _⟩ + finSumInt (fun i : Fin (n + 1) => f i.succ) := rfl
      have hsk0 : finSkip j0 ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
        unfold finSkip; simp [h0]
      have hskS : ∀ j : Fin n, finSkip j0 j.succ = (finSkip j0' j).succ := by
        intro j
        unfold finSkip
        by_cases hlt : j.val < k
        · have hlt2 : j.val + 1 < j0.val := by omega
          simp [hlt, hlt2, j0', Fin.succ]
        · have hlt2 : ¬ (j.val + 1 < j0.val) := by omega
          simp [hlt, hlt2, j0', Fin.succ]
      have hj0eq : j0 = j0'.succ := Fin.ext (by simp [j0', Fin.succ, h0])
      have hrhs : finSumInt (fun j : Fin (n + 1) => f (finSkip j0 j)) =
          f ⟨0, Nat.zero_lt_succ (n + 1)⟩ + finSumInt (fun j : Fin n => f (finSkip j0' j).succ) := by
        change f (finSkip j0 ⟨0, Nat.zero_lt_succ n⟩) +
               finSumInt (fun j : Fin n => f (finSkip j0 j.succ)) = _
        rw [hsk0]
        congr 1
        exact finSumInt_congr (fun j => by rw [hskS j])
      rw [hstep, hsub, hrhs, hj0eq]
      omega

/-- **Pure-`Init` Integer Kernel Theorem:** Every underdetermined `m × n` integer matrix (`m < n`)
has a nonzero integer kernel vector `v : Fin n → Int`. -/
theorem exists_nonzero_int_kernel :
    ∀ (m n : Nat), m < n → ∀ (A : Fin m → Fin n → Int),
      ∃ v : Fin n → Int, (∃ j : Fin n, v j ≠ 0) ∧ ∀ i : Fin m, finSumInt (fun j => A i j * v j) = 0
  | 0, n, hlt, _ => by
    refine ⟨fun j => if j.val = 0 then 1 else 0,
            ⟨⟨0, hlt⟩, by simp⟩,
            fun i => Fin.elim0 i⟩
  | m + 1, n, hlt, A => by
    by_cases hrow0 : ∀ j : Fin n, A ⟨0, Nat.zero_lt_succ m⟩ j = 0
    · rcases exists_nonzero_int_kernel m n (by omega) (fun i j => A i.succ j) with ⟨v, hnz, hker⟩
      refine ⟨v, hnz, ?_⟩
      intro i
      cases hi : i.val with
      | zero =>
        have hi0 : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
        subst hi0
        rw [finSumInt_congr (fun j => by rw [hrow0 j, Int.zero_mul])]
        exact finSumInt_zero
      | succ k =>
        have his : i = Fin.succ ⟨k, by omega⟩ := Fin.ext (by simp [Fin.succ, hi])
        rw [his]
        exact hker ⟨k, by omega⟩
    · have hex : ∃ j0 : Fin n, A ⟨0, Nat.zero_lt_succ m⟩ j0 ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        exact hrow0 (fun j => Classical.byContradiction (fun h => hno ⟨j, h⟩))
      rcases hex with ⟨j0, hcne⟩
      cases n with
      | zero => omega
      | succ n' =>
        let c : Int := A ⟨0, Nat.zero_lt_succ m⟩ j0
        let A' : Fin m → Fin n' → Int := fun i j =>
          c * A i.succ (finSkip j0 j) - A i.succ j0 * A ⟨0, Nat.zero_lt_succ m⟩ (finSkip j0 j)
        rcases exists_nonzero_int_kernel m n' (by omega) A' with ⟨v', ⟨j1, hj1ne⟩, hker'⟩
        -- Define `v` on `Fin (n' + 1)` by `v j0 = - ∑ A 0 (skip j0 j) * v' j`, `v (skip j0 j) = c * v' j`
        let v0 : Int := -(finSumInt (fun j : Fin n' => A ⟨0, Nat.zero_lt_succ m⟩ (finSkip j0 j) * v' j))
        let unskip (j : Fin (n' + 1)) : Option (Fin n') :=
          if h1 : j.val < j0.val then some ⟨j.val, by omega⟩
          else if h2 : j.val = j0.val then none
          else some ⟨j.val - 1, by omega⟩
        have hunskip_j0 : unskip j0 = none := by
          dsimp only [unskip]; simp
        have hunskip_skip : ∀ j : Fin n', unskip (finSkip j0 j) = some j := by
          intro j
          dsimp only [unskip, finSkip]
          by_cases hltj : j.val < j0.val
          · simp [hltj]
          · have h1 : ¬ (j.val + 1 < j0.val) := by omega
            have h2 : ¬ (j.val + 1 = j0.val) := by omega
            simp [hltj, h1, h2]
        let v : Fin (n' + 1) → Int := fun j =>
          match unskip j with
          | none => v0
          | some j' => c * v' j'
        have hv_j0 : v j0 = v0 := by dsimp only [v]; rw [hunskip_j0]
        have hv_skip : ∀ j : Fin n', v (finSkip j0 j) = c * v' j := by
          intro j; dsimp only [v]; rw [hunskip_skip j]
        refine ⟨v, ⟨finSkip j0 j1, ?_⟩, ?_⟩
        · rw [hv_skip j1]
          exact Int.mul_ne_zero hcne hj1ne
        · intro i
          rw [finSumInt_split j0]
          rw [hv_j0]
          rw [finSumInt_congr (fun j => by rw [hv_skip j])]
          cases hi : i.val with
          | zero =>
            have hi0 : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
            subst hi0
            have h1 : finSumInt (fun j : Fin n' => A ⟨0, Nat.zero_lt_succ m⟩ (finSkip j0 j) * (c * v' j)) =
                      c * finSumInt (fun j : Fin n' => A ⟨0, Nat.zero_lt_succ m⟩ (finSkip j0 j) * v' j) := by
              rw [← finSumInt_mul_left]
              apply finSumInt_congr; intro j
              rw [Int.mul_left_comm]
            rw [h1]
            dsimp only [c, v0]
            rw [Int.mul_neg]
            omega
          | succ k =>
            have his : i = Fin.succ ⟨k, by omega⟩ := Fin.ext (by simp [Fin.succ, hi])
            rw [his]
            have hk0 := hker' ⟨k, by omega⟩
            dsimp only [A'] at hk0
            have hexp : finSumInt (fun j : Fin n' =>
                (c * A (Fin.succ ⟨k, by omega⟩) (finSkip j0 j) -
                 A (Fin.succ ⟨k, by omega⟩) j0 * A ⟨0, Nat.zero_lt_succ m⟩ (finSkip j0 j)) * v' j) =
              finSumInt (fun j : Fin n' => A (Fin.succ ⟨k, by omega⟩) (finSkip j0 j) * (c * v' j)) -
              A (Fin.succ ⟨k, by omega⟩) j0 *
                finSumInt (fun j : Fin n' => A ⟨0, Nat.zero_lt_succ m⟩ (finSkip j0 j) * v' j) := by
              rw [← finSumInt_mul_left, ← finSumInt_sub]
              apply finSumInt_congr; intro j
              rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
              have : c * (A (Fin.succ ⟨k, by omega⟩) (finSkip j0 j) * v' j) =
                     A (Fin.succ ⟨k, by omega⟩) (finSkip j0 j) * (c * v' j) := by
                rw [Int.mul_left_comm]
              rw [this]
            rw [hexp] at hk0
            dsimp only [v0]
            rw [Int.mul_neg]
            omega





/-! ## Section 5B: Finite-Grid (`M = 1000`) Well-Founded Hoeffding Tail Bound (`7 * Pr[X ≥ t] < 1`) -/

def prodDen : List (Nat × Nat) → Nat
  | [] => 1
  | (_, d) :: rest => d * prodDen rest

def bernTailNum : Nat → List (Nat × Nat) → Nat
  | 0, ps => prodDen ps
  | _ + 1, [] => 0
  | t + 1, (num, den) :: rest => num * bernTailNum t rest + (den - num) * bernTailNum (t + 1) rest

def meanNum : List (Nat × Nat) → Nat
  | [] => 0
  | (num, den) :: rest => num * prodDen rest + den * meanNum rest

def gridTail : Nat → List Nat → Nat
  | 0, as => 1000 ^ as.length
  | _ + 1, [] => 0
  | t + 1, a :: as => a * gridTail t as + (1000 - a) * gridTail (t + 1) as


def numInterior : List Nat → Nat
  | [] => 0
  | a :: as => (if 0 < a ∧ a < 1000 then 1 else 0) + numInterior as

def sumSq : List Nat → Nat
  | [] => 0
  | a :: as => a * a + sumSq as

theorem prodDen_pos : ∀ ps : List (Nat × Nat), (∀ p ∈ ps, 0 < p.2) → 0 < prodDen ps
  | [], _ => Nat.zero_lt_one
  | (_, _) :: rest, h =>
    Nat.mul_pos (h _ (List.Mem.head _)) (prodDen_pos rest (fun p hp => h p (List.Mem.tail _ hp)))

theorem gridTail_le_pow : ∀ (t : Nat) (as : List Nat),
    (∀ a ∈ as, a ≤ 1000) → gridTail t as ≤ 1000 ^ as.length
  | 0, _, _ => by unfold gridTail; exact Nat.le_refl _
  | _ + 1, [], _ => Nat.zero_le _
  | t + 1, a :: as, h => by
    have ha : a ≤ 1000 := h a (List.Mem.head _)
    have has : ∀ x ∈ as, x ≤ 1000 := fun x hx => h x (List.Mem.tail _ hx)
    have h1 := gridTail_le_pow t as has
    have h2 := gridTail_le_pow (t + 1) as has
    unfold gridTail
    have hm1 := Nat.mul_le_mul_left a h1
    have hm2 := Nat.mul_le_mul_left (1000 - a) h2
    have hsum : a * 1000 ^ as.length + (1000 - a) * 1000 ^ as.length = 1000 ^ (a :: as).length := by
      rw [← Nat.add_mul, Nat.add_sub_of_le ha]
      simp [Nat.pow_succ, Nat.mul_comm]
    omega

theorem gridTail_antitone : ∀ (t : Nat) (as : List Nat),
    (∀ a ∈ as, a ≤ 1000) → gridTail (t + 1) as ≤ gridTail t as
  | 0, [], _ => by simp [gridTail]
  | 0, a :: as, h => gridTail_le_pow 1 (a :: as) h
  | t + 1, [], _ => by simp [gridTail]
  | t + 1, a :: as, h => by
    have has : ∀ x ∈ as, x ≤ 1000 := fun x hx => h x (List.Mem.tail _ hx)
    have h1 := gridTail_antitone t as has
    have h2 := gridTail_antitone (t + 1) as has
    unfold gridTail
    exact Nat.add_le_add (Nat.mul_le_mul_left a h1) (Nat.mul_le_mul_left (1000 - a) h2)

theorem gridTail_zero_of_lt : ∀ (t : Nat) (as : List Nat), as.length < t → gridTail t as = 0
  | 0, _, h => by omega
  | _ + 1, [], _ => rfl
  | t + 1, _ :: as, h => by
    simp only [List.length_cons] at h
    unfold gridTail
    rw [gridTail_zero_of_lt t as (by omega), gridTail_zero_of_lt (t + 1) as (by omega)]
    simp

theorem gridTail_mono_head {t a b : Nat} {as : List Nat}
    (hab : a ≤ b) (hb : b ≤ 1000) (has : ∀ x ∈ as, x ≤ 1000) :
    gridTail t (a :: as) ≤ gridTail t (b :: as) := by
  cases t with
  | zero => exact Nat.le_refl _
  | succ t =>
    unfold gridTail
    have hanti := gridTail_antitone t as has
    have hba : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
    have h1000 : 1000 - a = (1000 - b) + (b - a) := by omega
    have hlhs : a * gridTail t as + (1000 - a) * gridTail (t + 1) as =
        a * gridTail t as + (1000 - b) * gridTail (t + 1) as + (b - a) * gridTail (t + 1) as := by
      rw [h1000, Nat.add_mul]; omega
    have hrhs : b * gridTail t as + (1000 - b) * gridTail (t + 1) as =
        a * gridTail t as + (1000 - b) * gridTail (t + 1) as + (b - a) * gridTail t as := by
      have : b * gridTail t as = a * gridTail t as + (b - a) * gridTail t as := by
        conv => lhs; rw [hba]
        exact Nat.add_mul a (b - a) (gridTail t as)
      omega
    have hm := Nat.mul_le_mul_left (b - a) hanti
    omega

theorem gridTail_swap {a b : Nat} (ha : a ≤ 1000) (hb : b ≤ 1000) :
    ∀ (t : Nat) (rest : List Nat), gridTail t (a :: b :: rest) = gridTail t (b :: a :: rest)
  | 0, _ => rfl
  | 1, rest => by
    simp only [gridTail, List.length_cons, Nat.pow_succ]
    have h1 : 1000 ^ rest.length * 1000 = b * 1000 ^ rest.length + (1000 - b) * 1000 ^ rest.length := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hb, Nat.mul_comm]
    have h2 : 1000 ^ rest.length * 1000 = a * 1000 ^ rest.length + (1000 - a) * 1000 ^ rest.length := by
      rw [← Nat.add_mul, Nat.add_sub_of_le ha, Nat.mul_comm]
    conv => lhs; lhs; rhs; rw [h1]
    conv => rhs; lhs; rhs; rw [h2]
    simp only [Nat.mul_add]
    have e1 : a * (b * 1000 ^ rest.length) = b * (a * 1000 ^ rest.length) := Nat.mul_left_comm _ _ _
    have e2 : a * ((1000 - b) * 1000 ^ rest.length) = (1000 - b) * (a * 1000 ^ rest.length) := Nat.mul_left_comm _ _ _
    have e3 : (1000 - a) * (b * 1000 ^ rest.length) = b * ((1000 - a) * 1000 ^ rest.length) := Nat.mul_left_comm _ _ _
    have e4 : (1000 - a) * ((1000 - b) * gridTail (0 + 1) rest) = (1000 - b) * ((1000 - a) * gridTail (0 + 1) rest) := Nat.mul_left_comm _ _ _
    omega
  | t + 2, rest => by
    change a * (b * gridTail t rest + (1000 - b) * gridTail (t + 1) rest) +
           (1000 - a) * (b * gridTail (t + 1) rest + (1000 - b) * gridTail (t + 2) rest) =
           b * (a * gridTail t rest + (1000 - a) * gridTail (t + 1) rest) +
           (1000 - b) * (a * gridTail (t + 1) rest + (1000 - a) * gridTail (t + 2) rest)
    simp only [Nat.mul_add]
    have e1 : a * (b * gridTail t rest) = b * (a * gridTail t rest) := Nat.mul_left_comm _ _ _
    have e2 : a * ((1000 - b) * gridTail (t + 1) rest) = (1000 - b) * (a * gridTail (t + 1) rest) := Nat.mul_left_comm _ _ _
    have e3 : (1000 - a) * (b * gridTail (t + 1) rest) = b * ((1000 - a) * gridTail (t + 1) rest) := Nat.mul_left_comm _ _ _
    have e4 : (1000 - a) * ((1000 - b) * gridTail (t + 2) rest) = (1000 - b) * ((1000 - a) * gridTail (t + 2) rest) := Nat.mul_left_comm _ _ _
    omega

theorem gridTail_mono_all : ∀ (t : Nat) (as : List Nat) (c : Nat),
    c ≤ 1000 → (∀ a ∈ as, a ≤ c) → gridTail t as ≤ gridTail t (List.replicate as.length c)
  | _, [], _, _, _ => Nat.le_refl _
  | 0, _ :: _, _, _, _ => by simp [gridTail]
  | t + 1, a :: as, c, hc, h => by
    have ha : a ≤ c := h a (List.Mem.head _)
    have has : ∀ x ∈ as, x ≤ c := fun x hx => h x (List.Mem.tail _ hx)
    have has1000 : ∀ x ∈ as, x ≤ 1000 := fun x hx => Nat.le_trans (has x hx) hc
    have hstep1 : gridTail (t + 1) (a :: as) ≤ gridTail (t + 1) (c :: as) :=
      gridTail_mono_head ha hc has1000
    have ih1 := gridTail_mono_all t as c hc has
    have ih2 := gridTail_mono_all (t + 1) as c hc has
    have hstep2 : gridTail (t + 1) (c :: as) ≤ gridTail (t + 1) (c :: List.replicate as.length c) := by
      unfold gridTail
      exact Nat.add_le_add (Nat.mul_le_mul_left c ih1) (Nat.mul_le_mul_left (1000 - c) ih2)
    exact Nat.le_trans hstep1 hstep2

theorem gridTail_strip_zero (t : Nat) (as : List Nat) :
    gridTail t (0 :: as) = 1000 * gridTail t as := by
  cases t with
  | zero => simp [gridTail, Nat.pow_succ, Nat.mul_comm]
  | succ t => simp [gridTail]

theorem gridTail_strip_1000 (t : Nat) (as : List Nat) :
    gridTail (t + 1) (1000 :: as) = 1000 * gridTail t as := by
  simp [gridTail]

theorem gridTail_t1_le : ∀ (as : List Nat),
    (∀ a ∈ as, a ≤ 1000) → 1 ≤ as.length →
    gridTail 1 as ≤ sumNat as * 1000 ^ (as.length - 1)
  | [], _, h => by simp at h
  | [a], _, _ => by simp [gridTail, sumNat]
  | a :: b :: rest, h, _ => by
    have has : ∀ x ∈ b :: rest, x ≤ 1000 := fun x hx => h x (List.Mem.tail _ hx)
    have ih := gridTail_t1_le (b :: rest) has (by simp)
    have hlen1 : (b :: rest).length - 1 = rest.length := by simp
    have hlen2 : (a :: b :: rest).length - 1 = rest.length + 1 := by simp
    rw [hlen1] at ih
    rw [hlen2]
    change a * 1000 ^ (b :: rest).length + (1000 - a) * gridTail 1 (b :: rest) ≤
           (a + sumNat (b :: rest)) * 1000 ^ (rest.length + 1)
    have hbl : (b :: rest).length = rest.length + 1 := rfl
    rw [hbl]
    have h1 : (1000 - a) * gridTail 1 (b :: rest) ≤ 1000 * (sumNat (b :: rest) * 1000 ^ rest.length) :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left 1000 ih)
    have h2 : 1000 * (sumNat (b :: rest) * 1000 ^ rest.length) =
              sumNat (b :: rest) * 1000 ^ (rest.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm 1000, Nat.mul_assoc]
    rw [Nat.add_mul]
    omega

theorem gridTail_t2_le : ∀ (as : List Nat),
    (∀ a ∈ as, a ≤ 1000) → 2 ≤ as.length →
    gridTail 2 as ≤ sumNat as * sumNat as * 1000 ^ (as.length - 2)
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | [a, b], _, _ => by
    change a * (b * 1 + (1000 - b) * 0) + (1000 - a) * (b * 0 + (1000 - b) * 0) ≤
           (a + (b + 0)) * (a + (b + 0)) * 1000 ^ 0
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.pow_zero]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  | a :: b :: c :: rest, h, _ => by
    have has : ∀ x ∈ b :: c :: rest, x ≤ 1000 := fun x hx => h x (List.Mem.tail _ hx)
    have h1 := gridTail_t1_le (b :: c :: rest) has (by simp)
    have h2 := gridTail_t2_le (b :: c :: rest) has (by simp)
    let S := sumNat (b :: c :: rest)
    have hlen1 : (b :: c :: rest).length - 1 = rest.length + 1 := by simp
    have hlen2 : (b :: c :: rest).length - 2 = rest.length := by simp
    rw [hlen1] at h1
    rw [hlen2] at h2
    have hm1 : a * gridTail 1 (b :: c :: rest) ≤ a * (S * 1000 ^ (rest.length + 1)) :=
      Nat.mul_le_mul_left a h1
    have hm2 : (1000 - a) * gridTail 2 (b :: c :: rest) ≤ 1000 * (S * S * 1000 ^ rest.length) :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left 1000 h2)
    have heq1 : a * (S * 1000 ^ (rest.length + 1)) = (a * S) * 1000 ^ (rest.length + 1) :=
      (Nat.mul_assoc a S _).symm
    have heq2 : 1000 * (S * S * 1000 ^ rest.length) = (S * S) * 1000 ^ (rest.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm 1000, Nat.mul_assoc]
    have hcomb : (a * S + S * S) * 1000 ^ (rest.length + 1) ≤ ((a + S) * (a + S)) * 1000 ^ (rest.length + 1) := by
      apply Nat.mul_le_mul_right
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have htarget : (a :: b :: c :: rest).length - 2 = rest.length + 1 := by simp
    rw [htarget]
    change a * gridTail 1 (b :: c :: rest) + (1000 - a) * gridTail 2 (b :: c :: rest) ≤
           (a + S) * (a + S) * 1000 ^ (rest.length + 1)
    rw [Nat.add_mul] at hcomb
    omega

theorem gridTail_pair_int (t a b : Nat) (ha : a ≤ 1000) (hb : b ≤ 1000) (rest : List Nat) :
    ((gridTail (t + 2) (a :: b :: rest) : Nat) : Int) =
      (1000000 : Int) * (gridTail (t + 2) rest : Int) +
      (1000 : Int) * ((a : Int) + (b : Int)) * ((gridTail (t + 1) rest : Int) - (gridTail (t + 2) rest : Int)) +
      ((a : Int) * (b : Int)) * ((gridTail t rest : Int) + (gridTail (t + 2) rest : Int) - 2 * (gridTail (t + 1) rest : Int)) := by
  let G0 : Int := gridTail t rest
  let G1 : Int := gridTail (t + 1) rest
  let G2 : Int := gridTail (t + 2) rest
  have h1000a : ((1000 - a : Nat) : Int) = 1000 - (a : Int) := by omega
  have h1000b : ((1000 - b : Nat) : Int) = 1000 - (b : Int) := by omega
  have hcast : ((gridTail (t + 2) (a :: b :: rest) : Nat) : Int) =
      (a : Int) * ((b : Int) * G0 + (1000 - (b : Int)) * G1) +
      (1000 - (a : Int)) * ((b : Int) * G1 + (1000 - (b : Int)) * G2) := by
    change ((a * (b * gridTail t rest + (1000 - b) * gridTail (t + 1) rest) +
      (1000 - a) * (b * gridTail (t + 1) rest + (1000 - b) * gridTail (t + 2) rest) : Nat) : Int) = _
    simp only [Int.natCast_add, Int.natCast_mul, h1000a, h1000b, G0, G1, G2]
  rw [hcast]
  have hA : (a : Int) * ((b : Int) * G0 + (1000 - (b : Int)) * G1) =
      (a : Int) * (b : Int) * G0 + 1000 * (a : Int) * G1 - (a : Int) * (b : Int) * G1 := by
    rw [Int.mul_add, Int.sub_mul, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
    have : (a : Int) * 1000 * G1 = 1000 * (a : Int) * G1 := by rw [Int.mul_comm (a : Int) 1000]
    omega
  have hB : (1000 - (a : Int)) * ((b : Int) * G1 + (1000 - (b : Int)) * G2) =
      1000 * (b : Int) * G1 - (a : Int) * (b : Int) * G1 +
      1000000 * G2 - 1000 * (a : Int) * G2 - 1000 * (b : Int) * G2 + (a : Int) * (b : Int) * G2 := by
    rw [Int.mul_add, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : 1000 * ((b : Int) * G1) = 1000 * (b : Int) * G1 := (Int.mul_assoc _ _ _).symm
    have e2 : (a : Int) * ((b : Int) * G1) = (a : Int) * (b : Int) * G1 := (Int.mul_assoc _ _ _).symm
    have e3 : 1000 * (1000 * G2) = 1000000 * G2 := by rw [← Int.mul_assoc]; rfl
    have e4 : 1000 * ((b : Int) * G2) = 1000 * (b : Int) * G2 := (Int.mul_assoc _ _ _).symm
    have e5 : (a : Int) * (1000 * G2) = 1000 * (a : Int) * G2 := by rw [← Int.mul_assoc, Int.mul_comm (a : Int) 1000]
    have e6 : (a : Int) * ((b : Int) * G2) = (a : Int) * (b : Int) * G2 := (Int.mul_assoc _ _ _).symm
    omega
  have hR1 : (1000 : Int) * ((a : Int) + (b : Int)) * (G1 - G2) =
      1000 * (a : Int) * G1 + 1000 * (b : Int) * G1 - 1000 * (a : Int) * G2 - 1000 * (b : Int) * G2 := by
    rw [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  have hR2 : ((a : Int) * (b : Int)) * (G0 + G2 - 2 * G1) =
      (a : Int) * (b : Int) * G0 + (a : Int) * (b : Int) * G2 - 2 * ((a : Int) * (b : Int) * G1) := by
    rw [Int.mul_sub, Int.mul_add]
    have : (a : Int) * (b : Int) * (2 * G1) = 2 * ((a : Int) * (b : Int) * G1) := by
      rw [← Int.mul_assoc, Int.mul_comm ((a : Int) * (b : Int)) 2, Int.mul_assoc]
    omega
  have hgoal : (a : Int) * ((b : Int) * G0 + (1000 - (b : Int)) * G1) +
      (1000 - (a : Int)) * ((b : Int) * G1 + (1000 - (b : Int)) * G2) =
      1000000 * G2 + 1000 * ((a : Int) + (b : Int)) * (G1 - G2) +
      (a : Int) * (b : Int) * (G0 + G2 - 2 * G1) := by omega
  exact hgoal

theorem four_mul_prod_add_diff_sq (x y : Nat) (hxy : x ≤ y) :
    4 * (x * y) + (y - x) * (y - x) = (x + y) * (x + y) := by
  have hy : y = x + (y - x) := (Nat.add_sub_of_le hxy).symm
  conv => lhs; lhs; rhs; rw [hy]
  conv => rhs; lhs; rhs; rw [hy]
  conv => rhs; rhs; rhs; rw [hy]
  simp only [Nat.mul_add, Nat.add_mul]
  have c1 : (y - x) * x = x * (y - x) := Nat.mul_comm _ _
  omega

theorem gridTail_pair_improve (t a b : Nat) (ha0 : 0 < a) (hab : a + 2 ≤ b) (hb1 : b < 1000)
    (rest : List Nat) :
    ∃ a' b' : Nat, a' ≤ 1000 ∧ b' ≤ 1000 ∧ a' + b' = a + b ∧
      gridTail (t + 2) (a :: b :: rest) ≤ gridTail (t + 2) (a' :: b' :: rest) ∧
      10000000 * numInterior (a' :: b' :: rest) + sumSq (a' :: b' :: rest) <
      10000000 * numInterior (a :: b :: rest) + sumSq (a :: b :: rest) := by
  let G0 : Int := gridTail t rest
  let G1 : Int := gridTail (t + 1) rest
  let G2 : Int := gridTail (t + 2) rest
  by_cases hcoeff : 0 ≤ G0 + G2 - 2 * G1
  · let a' := (a + b) / 2
    let b' := (a + b + 1) / 2
    have hsum : a' + b' = a + b := by dsimp only [a', b']; omega
    have hle' : a' ≤ b' := by dsimp only [a', b']; omega
    have hplt : a * b < a' * b' := by
      have h1 := four_mul_prod_add_diff_sq a b (by omega)
      have h2 := four_mul_prod_add_diff_sq a' b' hle'
      rw [hsum] at h2
      have hba2 : 2 ≤ b - a := by omega
      have hd1 : 4 ≤ (b - a) * (b - a) := Nat.mul_le_mul hba2 hba2
      have hd2 : (b' - a') * (b' - a') ≤ 1 := by
        have : b' - a' ≤ 1 := by dsimp only [a', b']; omega
        exact Nat.mul_le_mul this this
      omega
    have hsq_lt : a' * a' + b' * b' < a * a + b * b := by
      have hsq : (a' + b') * (a' + b') = (a + b) * (a + b) := by rw [hsum]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add] at hsq
      have c1 : b' * a' = a' * b' := Nat.mul_comm _ _
      have c2 : b * a = a * b := Nat.mul_comm _ _
      omega
    refine ⟨a', b', by dsimp only [a']; omega, by dsimp only [b']; omega, hsum, ?_, ?_⟩
    · have e1 := gridTail_pair_int t a b (by omega) (by omega) rest
      have e2 := gridTail_pair_int t a' b' (by dsimp only [a']; omega) (by dsimp only [b']; omega) rest
      have hs : (a' : Int) + (b' : Int) = (a : Int) + (b : Int) := by omega
      rw [hs] at e2
      have hprod : (a : Int) * (b : Int) ≤ (a' : Int) * (b' : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul]; omega
      have hmul := Int.mul_le_mul_of_nonneg_right hprod hcoeff
      dsimp only [G0, G1, G2] at hmul
      omega
    · simp only [numInterior, sumSq]
      have hi1 : (if 0 < a ∧ a < 1000 then 1 else 0) = 1 := by simp [ha0, show a < 1000 by omega]
      have hi2 : (if 0 < b ∧ b < 1000 then 1 else 0) = 1 := by simp [show 0 < b by omega, hb1]
      have hi1' : (if 0 < a' ∧ a' < 1000 then 1 else 0) ≤ 1 := by split <;> omega
      have hi2' : (if 0 < b' ∧ b' < 1000 then 1 else 0) ≤ 1 := by split <;> omega
      omega
  · by_cases hsum : a + b ≤ 1000
    · refine ⟨0, a + b, by omega, hsum, by omega, ?_, ?_⟩
      · have e1 := gridTail_pair_int t a b (by omega) (by omega) rest
        have e2 := gridTail_pair_int t 0 (a + b) (by omega) hsum rest
        have hs : ((0 : Nat) : Int) + ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by omega
        rw [hs] at e2
        have hneg : G0 + G2 - 2 * G1 ≤ 0 := by omega
        have hprod_le : ((0 : Nat) : Int) * ((a + b : Nat) : Int) ≤ (a : Int) * (b : Int) := by
          simp; exact Int.mul_nonneg (by omega) (by omega)
        have hmul := Int.mul_le_mul_of_nonpos_right hprod_le hneg
        dsimp only [G0, G1, G2] at hmul
        omega
      · simp only [numInterior, sumSq]
        have hi1 : (if 0 < a ∧ a < 1000 then 1 else 0) = 1 := by simp [ha0, show a < 1000 by omega]
        have hi2 : (if 0 < b ∧ b < 1000 then 1 else 0) = 1 := by simp [show 0 < b by omega, hb1]
        have hi1' : (if 0 < 0 ∧ 0 < 1000 then 1 else 0) = 0 := by simp
        have hi2' : (if 0 < a + b ∧ a + b < 1000 then 1 else 0) ≤ 1 := by split <;> omega
        have hsq : (a + b) * (a + b) ≤ 1000000 := Nat.mul_le_mul hsum hsum
        omega
    · let a' := a + b - 1000
      have ha'le : a' ≤ 1000 := by dsimp only [a']; omega
      refine ⟨a', 1000, ha'le, Nat.le_refl _, by dsimp only [a']; omega, ?_, ?_⟩
      · have e1 := gridTail_pair_int t a b (by omega) (by omega) rest
        have e2 := gridTail_pair_int t a' 1000 ha'le (Nat.le_refl _) rest
        have hs : (a' : Int) + ((1000 : Nat) : Int) = (a : Int) + (b : Int) := by dsimp only [a']; omega
        rw [hs] at e2
        have hneg : G0 + G2 - 2 * G1 ≤ 0 := by omega
        have hprod_le : (a' : Int) * ((1000 : Nat) : Int) ≤ (a : Int) * (b : Int) := by
          have ha' : (a' : Int) = (a : Int) + (b : Int) - 1000 := by dsimp only [a']; omega
          have hnn : 0 ≤ (1000 - (a : Int)) * (1000 - (b : Int)) := Int.mul_nonneg (by omega) (by omega)
          have hid : (1000 - (a : Int)) * (1000 - (b : Int)) =
              1000000 - 1000 * (a : Int) - 1000 * (b : Int) + (a : Int) * (b : Int) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
            have : (a : Int) * 1000 = 1000 * (a : Int) := Int.mul_comm _ _
            omega
          have hid2 : (a' : Int) * ((1000 : Nat) : Int) = 1000 * (a : Int) + 1000 * (b : Int) - 1000000 := by
            rw [ha', Int.sub_mul, Int.add_mul]
            have : (a : Int) * 1000 = 1000 * (a : Int) := Int.mul_comm _ _
            have : (b : Int) * 1000 = 1000 * (b : Int) := Int.mul_comm _ _
            omega
          omega
        have hmul := Int.mul_le_mul_of_nonpos_right hprod_le hneg
        dsimp only [G0, G1, G2] at hmul
        omega
      · simp only [numInterior, sumSq]
        have hi1 : (if 0 < a ∧ a < 1000 then 1 else 0) = 1 := by simp [ha0, show a < 1000 by omega]
        have hi2 : (if 0 < b ∧ b < 1000 then 1 else 0) = 1 := by simp [show 0 < b by omega, hb1]
        have hi1' : (if 0 < a' ∧ a' < 1000 then 1 else 0) ≤ 1 := by split <;> omega
        have hi2' : (if 0 < 1000 ∧ 1000 < 1000 then 1 else 0) = 0 := by simp
        have hsq : a' * a' ≤ 1000000 := Nat.mul_le_mul ha'le ha'le
        omega

theorem gridTail_pull_mem :
    ∀ (as : List Nat) (x : Nat), (∀ a ∈ as, a ≤ 1000) → x ∈ as →
      ∃ rest : List Nat,
        rest.length + 1 = as.length ∧
        (∀ a ∈ rest, a ≤ 1000) ∧
        (∀ a ∈ rest, a ∈ as) ∧
        (∀ y ∈ as, y = x ∨ y ∈ rest) ∧
        sumNat (x :: rest) = sumNat as ∧
        numInterior (x :: rest) = numInterior as ∧
        sumSq (x :: rest) = sumSq as ∧
        ∀ t : Nat, gridTail t (x :: rest) = gridTail t as
  | [], _, _, hx => by cases hx
  | a :: as, x, hall, hx => by
    cases hx with
    | head =>
      refine ⟨as, by simp, fun y hy => hall y (List.Mem.tail _ hy),
              fun y hy => List.Mem.tail _ hy, ?_, rfl, rfl, rfl, fun _ => rfl⟩
      intro y hy
      cases hy with
      | head => exact Or.inl rfl
      | tail _ h => exact Or.inr h
    | tail _ htail =>
      have ha : a ≤ 1000 := hall a (List.Mem.head _)
      have has : ∀ y ∈ as, y ≤ 1000 := fun y hy => hall y (List.Mem.tail _ hy)
      rcases gridTail_pull_mem as x has htail with ⟨rest, hlen, hrest, hsub, hmem, hsum, hint, hsq, hgt⟩
      have hx1000 : x ≤ 1000 := has x htail
      refine ⟨a :: rest, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy
        cases hy with
        | head => exact ha
        | tail _ h => exact hrest y h
      · intro y hy
        cases hy with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail _ (hsub y h)
      · intro y hy
        cases hy with
        | head => exact Or.inr (List.Mem.head _)
        | tail _ h =>
          cases hmem y h with
          | inl heq => exact Or.inl heq
          | inr hr => exact Or.inr (List.Mem.tail _ hr)
      · simp only [sumNat] at hsum ⊢; omega
      · simp only [numInterior] at hint ⊢; omega
      · simp only [sumSq] at hsq ⊢; omega
      · intro t
        rw [gridTail_swap hx1000 ha t rest]
        cases t with
        | zero => simp [gridTail, hlen]
        | succ t' =>
          unfold gridTail
          rw [hgt t', hgt (t' + 1)]

/-- Strip all `0`s and `1000`s from `as` by pulling endpoints to the front. -/
theorem gridTail_strip_endpoints :
    ∀ (n : Nat) (as : List Nat) (t : Nat), as.length = n → (∀ a ∈ as, a ≤ 1000) →
      ∃ (bs : List Nat) (d z : Nat),
        bs.length + d + z = as.length ∧
        (∀ b ∈ bs, 0 < b ∧ b < 1000) ∧
        sumNat bs + 1000 * d = sumNat as ∧
        (∀ b ∈ bs, b ∈ as) ∧
        (d ≤ t → gridTail t as = 1000 ^ (d + z) * gridTail (t - d) bs) := by
  intro n
  induction n with
  | zero =>
    intro as t hlen _
    cases as with
    | nil =>
      refine ⟨[], 0, 0, rfl, fun _ h => False.elim (by cases h), rfl,
              fun _ h => False.elim (by cases h), ?_⟩
      intro _; simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro as t hlen hall
    by_cases h0 : 0 ∈ as
    · rcases gridTail_pull_mem as 0 hall h0 with ⟨rest, hrlen, hrest, hsub, _, hsum, _, _, hgt⟩
      rcases ih rest t (by omega) hrest with ⟨bs, d, z, hblen, hbint, hbsum, hbsub, hbgt⟩
      refine ⟨bs, d, z + 1, by omega, hbint, ?_, fun b hb => hsub b (hbsub b hb), ?_⟩
      · simp only [sumNat] at hsum; omega
      · intro hd
        rw [← hgt t, gridTail_strip_zero, hbgt hd]
        have : d + (z + 1) = (d + z) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm (1000 ^ (d + z)) 1000, Nat.mul_assoc]
    · by_cases h1 : 1000 ∈ as
      · rcases gridTail_pull_mem as 1000 hall h1 with ⟨rest, hrlen, hrest, hsub, _, hsum, _, _, hgt⟩
        cases t with
        | zero =>
          rcases ih rest 0 (by omega) hrest with ⟨bs, d, z, hblen, hbint, hbsum, hbsub, _⟩
          refine ⟨bs, d + 1, z, by omega, hbint, ?_, fun b hb => hsub b (hbsub b hb), fun hd => False.elim (by omega)⟩
          simp only [sumNat] at hsum; omega
        | succ t' =>
          rcases ih rest t' (by omega) hrest with ⟨bs, d, z, hblen, hbint, hbsum, hbsub, hbgt⟩
          refine ⟨bs, d + 1, z, by omega, hbint, ?_, fun b hb => hsub b (hbsub b hb), ?_⟩
          · simp only [sumNat] at hsum; omega
          · intro hd
            have hd' : d ≤ t' := by omega
            rw [← hgt (t' + 1), gridTail_strip_1000, hbgt hd']
            have hsub_t : t' + 1 - (d + 1) = t' - d := by omega
            have hpow : d + 1 + z = (d + z) + 1 := by omega
            rw [hsub_t, hpow, Nat.pow_succ, Nat.mul_comm (1000 ^ (d + z)) 1000, Nat.mul_assoc]
      · refine ⟨as, 0, 0, by omega, ?_, by omega, fun b hb => hb, fun _ => by simp⟩
        intro b hb
        have hle := hall b hb
        have hne0 : b ≠ 0 := fun heq => h0 (heq ▸ hb)
        have hne1 : b ≠ 1000 := fun heq => h1 (heq ▸ hb)
        omega

/-- Well-founded optimization: replace `as` by `as'` with equal length/sum, larger `gridTail (t + 2)`,
and all interior elements within `1` of each other. -/
theorem gridTail_optimize (t : Nat) :
    ∀ (M : Nat) (as : List Nat),
      10000000 * numInterior as + sumSq as = M →
      (∀ a ∈ as, a ≤ 1000) →
      ∃ as' : List Nat,
        as'.length = as.length ∧
        (∀ a ∈ as', a ≤ 1000) ∧
        sumNat as' = sumNat as ∧
        gridTail (t + 2) as ≤ gridTail (t + 2) as' ∧
        ∀ a ∈ as', ∀ b ∈ as', 0 < a → a < 1000 → 0 < b → b < 1000 → b ≤ a + 1 := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro as hM hall
    by_cases hgap : ∃ a ∈ as, ∃ b ∈ as, 0 < a ∧ a < 1000 ∧ 0 < b ∧ b < 1000 ∧ a + 2 ≤ b
    · rcases hgap with ⟨a, ha_mem, b, hb_mem, ha0, ha1, hb0, hb1, hab⟩
      rcases gridTail_pull_mem as a hall ha_mem with ⟨r1, hr1len, hr1all, _, hr1mem, hr1sum, hr1int, hr1sq, hr1gt⟩
      have hb_r1 : b ∈ r1 := by
        cases hr1mem b hb_mem with
        | inl heq => omega
        | inr hr => exact hr
      rcases gridTail_pull_mem r1 b hr1all hb_r1 with ⟨r2, hr2len, hr2all, _, _, hr2sum, hr2int, hr2sq, hr2gt⟩
      have heq_gt : gridTail (t + 2) (a :: b :: r2) = gridTail (t + 2) as := by
        rw [← hr1gt (t + 2)]
        unfold gridTail
        rw [hr2gt (t + 1), hr2gt (t + 2)]
      have heq_sum : sumNat (a :: b :: r2) = sumNat as := by
        rw [← hr1sum]; simp only [sumNat]; rw [← hr2sum]; rfl
      have heq_int : numInterior (a :: b :: r2) = numInterior as := by
        rw [← hr1int]; simp only [numInterior]; rw [← hr2int]; rfl
      have heq_sq : sumSq (a :: b :: r2) = sumSq as := by
        rw [← hr1sq]; simp only [sumSq]; rw [← hr2sq]; rfl
      rcases gridTail_pair_improve t a b ha0 hab hb1 r2 with
        ⟨a', b', ha'1000, hb'1000, hab'sum, hgt_imp, hm_lt⟩
      let as1 := a' :: b' :: r2
      have hM1 : 10000000 * numInterior as1 + sumSq as1 < M := by
        rw [← hM, ← heq_int, ← heq_sq]; exact hm_lt
      have hall1 : ∀ x ∈ as1, x ≤ 1000 := by
        intro x hx
        dsimp only [as1] at hx
        cases hx with
        | head => exact ha'1000
        | tail _ hx =>
          cases hx with
          | head => exact hb'1000
          | tail _ hx => exact hr2all x hx
      rcases ih (10000000 * numInterior as1 + sumSq as1) hM1 as1 rfl hall1 with
        ⟨as', hlen', hall', hsum', hgt', hspread'⟩
      refine ⟨as', ?_, hall', ?_, ?_, hspread'⟩
      · simp only [as1, List.length_cons] at hlen'; omega
      · rw [hsum', ← heq_sum]; simp only [as1, sumNat]; omega
      · exact Nat.le_trans (heq_gt ▸ hgt_imp) hgt'
    · refine ⟨as, rfl, hall, rfl, Nat.le_refl _, ?_⟩
      intro a ha b hb ha0 ha1 hb0 hb1
      apply Classical.byContradiction
      intro hnot
      exact hgap ⟨a, ha, b, hb, ha0, ha1, hb0, hb1, by omega⟩

/-- The 10 concrete near-uniform `M = 1000` grid tail inequalities (`3 ≤ t ≤ n ≤ 6`),
each strictly below `1 / 7` (verified directly by `decide`). -/
theorem gridTail_ten_cases :
    7 * gridTail 3 [336, 336, 336] < 1000 ^ 3 ∧
    7 * gridTail 3 [252, 252, 252, 252] < 1000 ^ 4 ∧
    7 * gridTail 4 [502, 502, 502, 502] < 1000 ^ 4 ∧
    7 * gridTail 3 [202, 202, 202, 202, 202] < 1000 ^ 5 ∧
    7 * gridTail 4 [402, 402, 402, 402, 402] < 1000 ^ 5 ∧
    7 * gridTail 5 [602, 602, 602, 602, 602] < 1000 ^ 5 ∧
    7 * gridTail 3 [168, 168, 168, 168, 168, 168] < 1000 ^ 6 ∧
    7 * gridTail 4 [335, 335, 335, 335, 335, 335] < 1000 ^ 6 ∧
    7 * gridTail 5 [502, 502, 502, 502, 502, 502] < 1000 ^ 6 ∧
    7 * gridTail 6 [668, 668, 668, 668, 668, 668] < 1000 ^ 6 := by decide

theorem sumNat_ge_len_mul_min :
    ∀ (bs : List Nat) (m : Nat), (∀ b ∈ bs, m ≤ b) → bs.length * m ≤ sumNat bs
  | [], _, _ => by simp [sumNat]
  | b :: bs, m, h => by
    have hb : m ≤ b := h b (List.Mem.head _)
    have ih := sumNat_ge_len_mul_min bs m (fun x hx => h x (List.Mem.tail _ hx))
    simp only [List.length_cons, sumNat, Nat.add_mul, Nat.one_mul]
    omega

/-- **Finite-Grid (`M = 1000`) Hoeffding Bound:** For any `n ≤ 6` grid variables `a_i ≤ 1000`,
threshold `t ≥ 3`, and `∑ a_i ≤ 1000 * (t - 2) + 6`, we have `7 * gridTail t as < 1000 ^ as.length`. -/
theorem gridTail_hoeffding_bound {t : Nat} (ht : 3 ≤ t) (as : List Nat)
    (hlen : as.length ≤ 6) (hall : ∀ a ∈ as, a ≤ 1000)
    (hsum : sumNat as ≤ 1000 * (t - 2) + 6) :
    7 * gridTail t as < 1000 ^ as.length := by
  have ht2 : t = (t - 2) + 2 := by omega
  rw [ht2]
  rcases gridTail_optimize (t - 2) (10000000 * numInterior as + sumSq as) as rfl hall with
    ⟨as', hlen', hall', hsum', hgt', hspread'⟩
  rw [← hlen']
  suffices h : 7 * gridTail ((t - 2) + 2) as' < 1000 ^ as'.length by omega
  rcases gridTail_strip_endpoints as'.length as' ((t - 2) + 2) rfl hall' with
    ⟨bs, d, z, hblen, hbint, hbsum, hbsub, hbgt⟩
  have hsum_as' : sumNat as' ≤ 1000 * (t - 2) + 6 := hsum'.symm ▸ hsum
  have hd_le : d ≤ t - 2 := by
    -- If d >= t - 1, then 1000 * d >= 1000 * (t - 1) > 1000 * (t - 2) + 6 >= sumNat as'!
    omega
  have hgt_eq : gridTail ((t - 2) + 2) as' = 1000 ^ (d + z) * gridTail (((t - 2) + 2) - d) bs :=
    hbgt (by omega)
  have hpow_eq : 1000 ^ as'.length = 1000 ^ (d + z) * 1000 ^ bs.length := by
    have : as'.length = (d + z) + bs.length := by omega
    rw [this, Nat.pow_add]
  rw [hgt_eq, hpow_eq]
  have hpow_pos : 0 < 1000 ^ (d + z) := Nat.pow_pos (by omega)
  suffices hcore : 7 * gridTail (((t - 2) + 2) - d) bs < 1000 ^ bs.length by
    have hmul := Nat.mul_lt_mul_of_pos_left hcore hpow_pos
    have hassoc : 7 * (1000 ^ (d + z) * gridTail (((t - 2) + 2) - d) bs) =
                  1000 ^ (d + z) * (7 * gridTail (((t - 2) + 2) - d) bs) := Nat.mul_left_comm _ _ _
    rw [hassoc]; exact hmul
  let t' := ((t - 2) + 2) - d
  change 7 * gridTail t' bs < 1000 ^ bs.length
  have hbs_sum : sumNat bs ≤ 1000 * (t' - 2) + 6 := by dsimp only [t']; omega
  have hbs_len : bs.length ≤ 6 := by omega
  have hbs_le1000 : ∀ b ∈ bs, b ≤ 1000 := fun b hb => Nat.le_of_lt (hbint b hb).2
  by_cases hlt : bs.length < t'
  · rw [gridTail_zero_of_lt t' bs hlt]; simp; exact Nat.pow_pos (by omega)
  · by_cases ht'2 : t' = 2
    · rw [ht'2] at hbs_sum ⊢
      have hle2 : 2 ≤ bs.length := by omega
      have hb2 := gridTail_t2_le bs hbs_le1000 hle2
      have h6 : sumNat bs ≤ 6 := by omega
      have hsq : sumNat bs * sumNat bs ≤ 36 := Nat.mul_le_mul h6 h6
      have h1 : 7 * gridTail 2 bs ≤ 252 * 1000 ^ (bs.length - 2) := by
        have := Nat.mul_le_mul_right (1000 ^ (bs.length - 2)) hsq
        omega
      have h2 : 1000 ^ bs.length = 1000000 * 1000 ^ (bs.length - 2) := by
        have : bs.length = 2 + (bs.length - 2) := by omega
        conv => lhs; rw [this, Nat.pow_add]
      have hpos : 0 < 1000 ^ (bs.length - 2) := Nat.pow_pos (by omega)
      rw [h2]; omega
    · -- Now `3 ≤ t' ≤ bs.length ≤ 6`! Every element of `bs` is ≤ `(1000 * (t' - 2) + 6) / bs.length + 1`!
      have ht'3 : 3 ≤ t' := by dsimp only [t']; omega
      have hbound_el : ∀ b ∈ bs, b ≤ (1000 * (t' - 2) + 6) / bs.length + 1 := by
        intro b hb
        have hall_ge : ∀ x ∈ bs, b - 1 ≤ x := by
          intro x hx
          have h1 := hspread' x (hbsub x hx) b (hbsub b hb) (hbint x hx).1 (hbint x hx).2 (hbint b hb).1 (hbint b hb).2
          omega
        have hsm := sumNat_ge_len_mul_min bs (b - 1) hall_ge
        have hmul : bs.length * (b - 1) ≤ 1000 * (t' - 2) + 6 := Nat.le_trans hsm hbs_sum
        have hdiv : b - 1 ≤ (1000 * (t' - 2) + 6) / bs.length := by
          have hpos : 0 < bs.length := by omega
          exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hmul)
        omega
      have hc10 := gridTail_ten_cases
      have hmono := fun (c : Nat) (hc : c ≤ 1000) (hb : ∀ x ∈ bs, x ≤ c) =>
        gridTail_mono_all t' bs c hc hb
      have hcases : (bs.length = 3 ∧ t' = 3) ∨
          (bs.length = 4 ∧ t' = 3) ∨ (bs.length = 4 ∧ t' = 4) ∨
          (bs.length = 5 ∧ t' = 3) ∨ (bs.length = 5 ∧ t' = 4) ∨ (bs.length = 5 ∧ t' = 5) ∨
          (bs.length = 6 ∧ t' = 3) ∨ (bs.length = 6 ∧ t' = 4) ∨ (bs.length = 6 ∧ t' = 5) ∨
          (bs.length = 6 ∧ t' = 6) := by omega
      rcases hcases with ⟨hn, ht0⟩ | ⟨hn, ht0⟩ | ⟨hn, ht0⟩ | ⟨hn, ht0⟩ | ⟨hn, ht0⟩ |
                         ⟨hn, ht0⟩ | ⟨hn, ht0⟩ | ⟨hn, ht0⟩ | ⟨hn, ht0⟩ | ⟨hn, ht0⟩
      · have hm := hmono 336 (by omega) (fun x hx => by have := hbound_el x hx; rw [hn, ht0] at this; exact this)
        rw [hn, ht0] at hm ⊢; have := hc10.1; simp only [List.replicate] at hm; omega
      · have hm := hmono 252 (by omega) (fun x hx => by have := hbound_el x hx; rw [hn, ht0] at this; exact this)
        rw [hn, ht0] at hm ⊢; have := hc10.2.1; simp only [List.replicate] at hm; omega
      · have hm := hmono 502 (by omega) (fun x hx => by have := hbound_el x hx; rw [hn, ht0] at this; exact this)
        rw [hn, ht0] at hm ⊢; have := hc10.2.2.1; simp only [List.replicate] at hm; omega
      · have hm := hmono 202 (by omega) (fun x hx => by have := hbound_el x hx; rw [hn, ht0] at this; exact this)
        rw [hn, ht0] at hm ⊢; have := hc10.2.2.2.1; simp only [List.replicate] at hm; omega
      · have hm := hmono 402 (by omega) (fun x hx => by have := hbound_el x hx; rw [hn, ht0] at this; exact this)
        rw [hn, ht0] at hm ⊢; have := hc10.2.2.2.2.1; simp only [List.replicate] at hm; omega
      · have hm := hmono 602 (by omega) (fun x hx => by have := hbound_el x hx; rw [hn, ht0] at this; exact this)
        rw [hn, ht0] at hm ⊢; have := hc10.2.2.2.2.2.1; simp only [List.replicate] at hm; omega
      · have hm := hmono 168 (by omega) (fun x hx => by have := hbound_el x hx; rw [hn, ht0] at this; exact this)
        rw [hn, ht0] at hm ⊢; have := hc10.2.2.2.2.2.2.1; simp only [List.replicate] at hm; omega
      · have hm := hmono 335 (by omega) (fun x hx => by have := hbound_el x hx; rw [hn, ht0] at this; exact this)
        rw [hn, ht0] at hm ⊢; have := hc10.2.2.2.2.2.2.2.1; simp only [List.replicate] at hm; omega
      · have hm := hmono 502 (by omega) (fun x hx => by have := hbound_el x hx; rw [hn, ht0] at this; exact this)
        rw [hn, ht0] at hm ⊢; have := hc10.2.2.2.2.2.2.2.2.1; simp only [List.replicate] at hm; omega
      · have hm := hmono 668 (by omega) (fun x hx => by have := hbound_el x hx; rw [hn, ht0] at this; exact this)
        rw [hn, ht0] at hm ⊢; have := hc10.2.2.2.2.2.2.2.2.2; simp only [List.replicate] at hm; omega

/-- Round each rational `num / den ∈ [0, 1]` up to the `M = 1000` grid. -/
def roundUp1000 (ps : List (Nat × Nat)) : List Nat :=
  ps.map fun p => (1000 * p.1 + p.2 - 1) / p.2

theorem roundUp1000_le_1000 : ∀ ps : List (Nat × Nat),
    (∀ p ∈ ps, 0 < p.2 ∧ p.1 ≤ p.2) → ∀ a ∈ roundUp1000 ps, a ≤ 1000 := by
  intro ps h a ha
  unfold roundUp1000 at ha
  rcases List.mem_map.mp ha with ⟨⟨num, den⟩, hmem, rfl⟩
  have hp := h (num, den) hmem; dsimp only at hp
  have : 1000 * num + den - 1 < 1001 * den := by
    have : 1000 * num ≤ 1000 * den := Nat.mul_le_mul_left 1000 hp.2
    omega
  have := (Nat.div_lt_iff_lt_mul hp.1).mpr this
  dsimp only; omega

theorem bernTailNum_le_gridTail :
    ∀ (t : Nat) (ps : List (Nat × Nat)),
      (∀ p ∈ ps, 0 < p.2 ∧ p.1 ≤ p.2) →
      1000 ^ ps.length * bernTailNum t ps ≤ gridTail t (roundUp1000 ps) * prodDen ps
  | 0, ps, _ => by
    simp [bernTailNum, gridTail, roundUp1000]
  | _ + 1, [], _ => by simp [bernTailNum, gridTail, roundUp1000]
  | t + 1, (num, den) :: rest, h => by
    have hp := h (num, den) (List.Mem.head _); dsimp only at hp
    have hrest : ∀ p ∈ rest, 0 < p.2 ∧ p.1 ≤ p.2 := fun p hp => h p (List.Mem.tail _ hp)
    have ih1 := bernTailNum_le_gridTail t rest hrest
    have ih2 := bernTailNum_le_gridTail (t + 1) rest hrest
    let a := (1000 * num + den - 1) / den
    have ha_le : a ≤ 1000 := by
      have : 1000 * num + den - 1 < 1001 * den := by
        have := Nat.mul_le_mul_left 1000 hp.2; omega
      have := (Nat.div_lt_iff_lt_mul hp.1).mpr this
      omega
    have ha_ge : 1000 * num ≤ a * den := by
      have hdiv := Nat.div_add_mod (1000 * num + den - 1) den
      have hmod := Nat.mod_lt (1000 * num + den - 1) hp.1
      rw [Nat.mul_comm] at hdiv
      dsimp only [a]; omega
    have hanti := gridTail_antitone t (roundUp1000 rest) (roundUp1000_le_1000 rest hrest)
    have hstep1 : 1000 ^ ((num, den) :: rest).length * bernTailNum (t + 1) ((num, den) :: rest) ≤
        (1000 * num * gridTail t (roundUp1000 rest) +
         1000 * (den - num) * gridTail (t + 1) (roundUp1000 rest)) * prodDen rest := by
      simp only [List.length_cons, Nat.pow_succ, bernTailNum]
      have hlhs : 1000 ^ rest.length * 1000 * (num * bernTailNum t rest + (den - num) * bernTailNum (t + 1) rest) =
          1000 * num * (1000 ^ rest.length * bernTailNum t rest) +
          1000 * (den - num) * (1000 ^ rest.length * bernTailNum (t + 1) rest) := by
        rw [Nat.mul_add]
        congr 1
        · rw [Nat.mul_comm (1000 ^ rest.length) 1000, Nat.mul_assoc,
              Nat.mul_left_comm (1000 ^ rest.length) num, ← Nat.mul_assoc]
        · rw [Nat.mul_comm (1000 ^ rest.length) 1000, Nat.mul_assoc,
              Nat.mul_left_comm (1000 ^ rest.length) (den - num), ← Nat.mul_assoc]
      rw [hlhs, Nat.add_mul, Nat.mul_assoc (1000 * num), Nat.mul_assoc (1000 * (den - num))]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ ih1) (Nat.mul_le_mul_left _ ih2)
    have hstep2 : 1000 * num * gridTail t (roundUp1000 rest) +
                  1000 * (den - num) * gridTail (t + 1) (roundUp1000 rest) ≤
                  (a * gridTail t (roundUp1000 rest) +
                   (1000 - a) * gridTail (t + 1) (roundUp1000 rest)) * den := by
      have h1000d : 1000 * num + 1000 * (den - num) = 1000 * den := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hp.2]
      have had : a * den + (1000 - a) * den = 1000 * den := by
        rw [← Nat.add_mul, Nat.add_sub_of_le ha_le]
      have hdiff : 1000 * (den - num) = (1000 - a) * den + (a * den - 1000 * num) := by omega
      have h1 : (a * gridTail t (roundUp1000 rest) + (1000 - a) * gridTail (t + 1) (roundUp1000 rest)) * den =
                a * den * gridTail t (roundUp1000 rest) + (1000 - a) * den * gridTail (t + 1) (roundUp1000 rest) := by
        rw [Nat.add_mul, Nat.mul_right_comm a _ den, Nat.mul_right_comm (1000 - a) _ den]
      have h2 : a * den * gridTail t (roundUp1000 rest) =
                1000 * num * gridTail t (roundUp1000 rest) + (a * den - 1000 * num) * gridTail t (roundUp1000 rest) := by
        rw [← Nat.add_mul, Nat.add_sub_of_le ha_ge]
      have h3 : 1000 * (den - num) * gridTail (t + 1) (roundUp1000 rest) =
                (1000 - a) * den * gridTail (t + 1) (roundUp1000 rest) +
                (a * den - 1000 * num) * gridTail (t + 1) (roundUp1000 rest) := by
        rw [hdiff, Nat.add_mul]
      have hm := Nat.mul_le_mul_left (a * den - 1000 * num) hanti
      omega
    have hstep3 := Nat.mul_le_mul_right (prodDen rest) hstep2
    have hrhs : (a * gridTail t (roundUp1000 rest) + (1000 - a) * gridTail (t + 1) (roundUp1000 rest)) * den * prodDen rest =
                gridTail (t + 1) (roundUp1000 ((num, den) :: rest)) * prodDen ((num, den) :: rest) := by
      simp only [roundUp1000, List.map_cons, gridTail, prodDen, a]
      rw [Nat.mul_assoc]
    exact Nat.le_trans hstep1 (hrhs ▸ hstep3)

theorem sumNat_roundUp1000_le :
    ∀ (ps : List (Nat × Nat)),
      (∀ p ∈ ps, 0 < p.2) →
      sumNat (roundUp1000 ps) * prodDen ps ≤ 1000 * meanNum ps + ps.length * prodDen ps
  | [], _ => by simp [roundUp1000, sumNat, meanNum, prodDen]
  | (num, den) :: rest, h => by
    have hd : 0 < den := h (num, den) (List.Mem.head _)
    have hrest : ∀ p ∈ rest, 0 < p.2 := fun p hp => h p (List.Mem.tail _ hp)
    have ih := sumNat_roundUp1000_le rest hrest
    let a := (1000 * num + den - 1) / den
    have ha_hi : a * den ≤ 1000 * num + den - 1 := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (1000 * num + den - 1) den
    have ha_hi' : a * den ≤ 1000 * num + den := by omega
    simp only [roundUp1000, List.map_cons, sumNat, prodDen, meanNum, List.length_cons] at ih ⊢
    have h1 : (a + sumNat (roundUp1000 rest)) * (den * prodDen rest) =
              (a * den) * prodDen rest + den * (sumNat (roundUp1000 rest) * prodDen rest) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm (sumNat _) den _]
    have hm1 : a * den * prodDen rest ≤ (1000 * num + den) * prodDen rest :=
      Nat.mul_le_mul_right _ ha_hi'
    have hm2 : den * (sumNat (roundUp1000 rest) * prodDen rest) ≤
               den * (1000 * meanNum rest + rest.length * prodDen rest) :=
      Nat.mul_le_mul_left den ih
    have hrhs : 1000 * (num * prodDen rest + den * meanNum rest) + (rest.length + 1) * (den * prodDen rest) =
                (1000 * num + den) * prodDen rest + den * (1000 * meanNum rest + rest.length * prodDen rest) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      have e1 : 1000 * (num * prodDen rest) = 1000 * num * prodDen rest := (Nat.mul_assoc _ _ _).symm
      have e2 : 1000 * (den * meanNum rest) = den * (1000 * meanNum rest) := Nat.mul_left_comm _ _ _
      have e3 : rest.length * (den * prodDen rest) = den * (rest.length * prodDen rest) := Nat.mul_left_comm _ _ _
      omega
    dsimp only [roundUp1000] at h1 hm1 hm2 hrhs
    dsimp only [a] at h1 hm1
    omega

/-- **Main Independent-Bernoulli Tail Theorem (`≤ 6` Draws, Pure `Init`):**
If `ps.length ≤ 6`, `3 ≤ t`, every `p_i = num_i / den_i ∈ [0, 1]`, and `∑ p_i < t - 2`,
then `7 * bernTailNum t ps < prodDen ps` (so the union bound over `B ≤ 7` bins is `< 1`). -/
theorem bernTailNum_lt_seventh {t : Nat} (ht : 3 ≤ t) (ps : List (Nat × Nat))
    (hlen : ps.length ≤ 6) (hp : ∀ p ∈ ps, 0 < p.2 ∧ p.1 ≤ p.2)
    (hmean : meanNum ps < (t - 2) * prodDen ps) :
    7 * bernTailNum t ps < prodDen ps := by
  have hpd_pos : 0 < prodDen ps := prodDen_pos ps (fun p h => (hp p h).1)
  let as := roundUp1000 ps
  have has_len : as.length ≤ 6 := by simp only [as, roundUp1000, List.length_map]; exact hlen
  have has_1000 : ∀ a ∈ as, a ≤ 1000 := roundUp1000_le_1000 ps hp
  have has_sum : sumNat as ≤ 1000 * (t - 2) + 6 := by
    have h1 := sumNat_roundUp1000_le ps (fun p h => (hp p h).1)
    have h2 : 1000 * meanNum ps + ps.length * prodDen ps ≤ (1000 * (t - 2) + 6) * prodDen ps := by
      have hm : 1000 * meanNum ps ≤ 1000 * ((t - 2) * prodDen ps) :=
        Nat.mul_le_mul_left 1000 (Nat.le_of_lt hmean)
      have hl : ps.length * prodDen ps ≤ 6 * prodDen ps := Nat.mul_le_mul_right _ hlen
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    have h3 : sumNat as * prodDen ps ≤ (1000 * (t - 2) + 6) * prodDen ps := Nat.le_trans h1 h2
    exact Nat.le_of_mul_le_mul_right h3 hpd_pos
  have hgrid := gridTail_hoeffding_bound ht as has_len has_1000 has_sum
  have hle := bernTailNum_le_gridTail t ps hp
  have hpow_eq : 1000 ^ as.length = 1000 ^ ps.length := by simp only [as, roundUp1000, List.length_map]
  rw [hpow_eq] at hgrid
  have hle' : 1000 ^ ps.length * bernTailNum t ps ≤ gridTail t as * prodDen ps := hle
  have h1 : 1000 ^ ps.length * (7 * bernTailNum t ps) ≤ 7 * gridTail t as * prodDen ps := by
    have := Nat.mul_le_mul_left 7 hle'
    have hl : 7 * (1000 ^ ps.length * bernTailNum t ps) = 1000 ^ ps.length * (7 * bernTailNum t ps) :=
      Nat.mul_left_comm _ _ _
    have hr : 7 * (gridTail t as * prodDen ps) = 7 * gridTail t as * prodDen ps := (Nat.mul_assoc _ _ _).symm
    omega
  have h2 : 7 * gridTail t as * prodDen ps < 1000 ^ ps.length * prodDen ps :=
    Nat.mul_lt_mul_of_pos_right hgrid hpd_pos
  have h3 : 1000 ^ ps.length * (7 * bernTailNum t ps) < 1000 ^ ps.length * prodDen ps :=
    Nat.lt_of_le_of_lt h1 h2
  exact Nat.lt_of_mul_lt_mul_left h3




/-! ## Section 5C: Support Reduction & Exact Finite-Space Rounding (`exists_int_rounding`) -/


def finSumNat : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSumNat (fun i => f i.succ)

theorem finSumNat_zero : ∀ {n : Nat}, finSumNat (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | _ + 1 => by simp [finSumNat, finSumNat_zero]

theorem finSumNat_add : ∀ {n : Nat} (f g : Fin n → Nat),
    finSumNat (fun i => f i + g i) = finSumNat f + finSumNat g
  | 0, _, _ => rfl
  | _ + 1, f, g => by simp only [finSumNat, finSumNat_add]; omega

theorem finSumNat_mul_left : ∀ {n : Nat} (c : Nat) (f : Fin n → Nat),
    finSumNat (fun i => c * f i) = c * finSumNat f
  | 0, _, _ => by simp [finSumNat]
  | _ + 1, c, f => by simp only [finSumNat, finSumNat_mul_left, Nat.mul_add]

theorem finSumNat_congr : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i = g i) → finSumNat f = finSumNat g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [finSumNat, h ⟨0, Nat.zero_lt_succ _⟩]
    rw [finSumNat_congr (fun i => h i.succ)]

theorem finSumNat_le : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → finSumNat f ≤ finSumNat g
  | 0, _, _, _ => Nat.le_refl _
  | _ + 1, _, _, h =>
    Nat.add_le_add (h ⟨0, Nat.zero_lt_succ _⟩) (finSumNat_le (fun i => h i.succ))

theorem finSumNat_lt_of_le_exists_lt : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → (∃ i, f i < g i) → finSumNat f < finSumNat g
  | 0, _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, f, g, hle, ⟨i, hlt⟩ => by
    cases hi : i.val with
    | zero =>
      have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
      subst hi0
      have hrest := finSumNat_le (fun j : Fin n => hle j.succ)
      unfold finSumNat; omega
    | succ k =>
      have his : i = Fin.succ ⟨k, by omega⟩ := Fin.ext (by simp [Fin.succ, hi])
      rw [his] at hlt
      have hrest := finSumNat_lt_of_le_exists_lt (fun j : Fin n => hle j.succ) ⟨⟨k, by omega⟩, hlt⟩
      have h0 := hle ⟨0, Nat.zero_lt_succ n⟩
      unfold finSumNat; omega

theorem finSumNat_cast_int : ∀ {n : Nat} (f : Fin n → Nat),
    ((finSumNat f : Nat) : Int) = finSumInt (fun i => (f i : Int))
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [finSumNat, finSumInt, Int.natCast_add, finSumNat_cast_int]

theorem finSumNat_eq_zero_iff : ∀ {n : Nat} (f : Fin n → Nat),
    finSumNat f = 0 ↔ ∀ i, f i = 0
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, f => by
    constructor
    · intro h i
      unfold finSumNat at h
      have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = 0 := by omega
      have hr : finSumNat (fun j : Fin n => f j.succ) = 0 := by omega
      cases hi : i.val with
      | zero =>
        have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
        rw [this]; exact h0
      | succ k =>
        have : i = Fin.succ ⟨k, by omega⟩ := Fin.ext (by simp [Fin.succ, hi])
        rw [this]; exact (finSumNat_eq_zero_iff _).mp hr ⟨k, by omega⟩
    · intro h
      unfold finSumNat
      rw [h ⟨0, Nat.zero_lt_succ n⟩, (finSumNat_eq_zero_iff _).mpr (fun j => h j.succ)]

theorem finSumNat_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSumNat (fun i => finSumNat (fun j => f i j)) =
    finSumNat (fun j => finSumNat (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = finSumNat (fun _ : Fin n => 0)
    rw [finSumNat_zero]
  | succ m ih =>
    simp only [finSumNat]
    rw [ih (fun i j => f i.succ j), ← finSumNat_add]

def finList : ∀ (n : Nat), List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    cases hi : i.val with
    | zero =>
      have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
      rw [this]; exact List.Mem.head _
    | succ k =>
      have : i = Fin.succ ⟨k, by omega⟩ := Fin.ext (by simp [Fin.succ, hi])
      rw [this]; exact List.Mem.tail _ (List.mem_map.mpr ⟨⟨k, by omega⟩, mem_finList _, rfl⟩)

def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

theorem finSumInt_getElem {α : Type} :
    ∀ (L : List α) (f : α → Int),
      finSumInt (fun j : Fin L.length => f L[j]) = listSumInt (L.map f)
  | [], _ => rfl
  | x :: xs, f => by
    simp only [List.length_cons, finSumInt, List.map_cons, listSumInt]
    congr 1
    exact finSumInt_getElem xs f

theorem finSumInt_eq_listSumInt_finList :
    ∀ {n : Nat} (f : Fin n → Int), finSumInt f = listSumInt ((finList n).map f)
  | 0, _ => rfl
  | n + 1, f => by
    simp only [finSumInt, finList, List.map_cons, listSumInt, List.map_map]
    rw [finSumInt_eq_listSumInt_finList (fun i : Fin n => f i.succ)]
    rfl


theorem sumNat_map_finList : ∀ {n : Nat} (f : Fin n → Nat),
    sumNat ((finList n).map f) = finSumNat f
  | 0, _ => rfl
  | n + 1, f => by
    simp only [finList, List.map_cons, sumNat, finSumNat, List.map_map]
    exact congrArg (f ⟨0, Nat.zero_lt_succ n⟩ + ·) (sumNat_map_finList (fun i : Fin n => f i.succ))

theorem finSumNat_ite_eq : ∀ {m : Nat} (x : Fin m) (f : Fin m → Nat),
    finSumNat (fun i : Fin m => if i = x then f i else 0) = f x
  | 0, x, _ => Fin.elim0 x
  | m + 1, ⟨0, _⟩, f => by
    unfold finSumNat
    have hz : finSumNat (fun i : Fin m => if i.succ = (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) then f i.succ else 0) = 0 := by
      apply (finSumNat_eq_zero_iff _).mpr; intro i
      have hne : i.succ ≠ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) := fun h => by
        have := congrArg Fin.val h; simp [Fin.succ] at this
      rw [ite_eq_right_iff]; intro heq; exact absurd heq hne
    dsimp only; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hz, Nat.add_zero]
  | m + 1, ⟨k + 1, hk⟩, f => by
    unfold finSumNat
    have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨k + 1, hk⟩ := fun h => by
      have := congrArg Fin.val h; simp at this
    simp only [hne, ↓reduceIte, Nat.zero_add]
    have hcongr : finSumNat (fun i : Fin m => if i.succ = ⟨k + 1, hk⟩ then f i.succ else 0) =
                  finSumNat (fun i : Fin m => if i = ⟨k, by omega⟩ then f i.succ else 0) := by
      apply finSumNat_congr; intro i
      by_cases heq : i = ⟨k, by omega⟩
      · subst heq; simp [Fin.succ]
      · have hne2 : i.succ ≠ (⟨k + 1, hk⟩ : Fin (m + 1)) := fun h =>
          heq (Fin.ext (by have := congrArg Fin.val h; simp [Fin.succ] at this; exact this))
        simp [heq, hne2]
    rw [hcongr]
    exact finSumNat_ite_eq ⟨k, by omega⟩ (fun i => f i.succ)

theorem finSumNat_ite_eq_left {m : Nat} (x : Fin m) (f : Fin m → Nat) :
    finSumNat (fun i : Fin m => if x = i then f i else 0) = f x := by
  have hc : finSumNat (fun i : Fin m => if x = i then f i else 0) =
            finSumNat (fun i : Fin m => if i = x then f i else 0) := by
    apply finSumNat_congr; intro i
    by_cases h : x = i
    · subst h; simp
    · have h' : i ≠ x := fun heq => h heq.symm
      simp [h, h']
  rw [hc]
  exact finSumNat_ite_eq x f

theorem finSumInt_ite_eq_left : ∀ {m : Nat} (x : Fin m) (val : Int),
    finSumInt (fun i : Fin m => if x = i then val else 0) = val
  | 0, x, _ => Fin.elim0 x
  | m + 1, ⟨0, _⟩, val => by
    unfold finSumInt
    have hz : finSumInt (fun i : Fin m => if (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = i.succ then val else 0) = 0 := by
      have hc : finSumInt (fun i : Fin m => if (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = i.succ then val else 0) =
                finSumInt (fun _ : Fin m => (0 : Int)) := by
        apply finSumInt_congr; intro i
        have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ i.succ := fun h => by
          have := congrArg Fin.val h; simp [Fin.succ] at this
        rw [ite_eq_right_iff]; intro heq; exact absurd heq hne
      rw [hc, finSumInt_zero]
    dsimp only; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hz, Int.add_zero]
  | m + 1, ⟨k + 1, hk⟩, val => by
    unfold finSumInt
    have hne : (⟨k + 1, hk⟩ : Fin (m + 1)) ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => by
      have := congrArg Fin.val h; simp at this
    simp only [hne, ↓reduceIte, Int.zero_add]
    have hcongr : finSumInt (fun i : Fin m => if (⟨k + 1, hk⟩ : Fin (m + 1)) = i.succ then val else 0) =
                  finSumInt (fun i : Fin m => if (⟨k, by omega⟩ : Fin m) = i then val else 0) := by
      apply finSumInt_congr; intro i
      by_cases heq : (⟨k, by omega⟩ : Fin m) = i
      · subst heq; simp [Fin.succ]
      · have hne2 : (⟨k + 1, hk⟩ : Fin (m + 1)) ≠ i.succ := fun h =>
          heq (Fin.ext (by have := congrArg Fin.val h; simp [Fin.succ] at this; exact this))
        simp [heq, hne2]
    rw [hcongr]
    exact finSumInt_ite_eq_left ⟨k, by omega⟩ val

theorem listSumInt_filter_eq {α : Type} :
    ∀ (L : List α) (p : α → Bool) (f : α → Int),
      (∀ x ∈ L, p x = false → f x = 0) →
      listSumInt ((L.filter p).map f) = listSumInt (L.map f)
  | [], _, _, _ => rfl
  | x :: xs, p, f, h => by
    have hxs : ∀ y ∈ xs, p y = false → f y = 0 := fun y hy => h y (List.Mem.tail _ hy)
    have ih := listSumInt_filter_eq xs p f hxs
    cases hpx : p x
    · have hfx : f x = 0 := h x (List.Mem.head _) hpx
      simp [List.filter, hpx, listSumInt, hfx, ih]
    · simp [List.filter, hpx, listSumInt, ih]

theorem finSumNat_eq_length_filter {n : Nat} (p : Fin n → Bool) :
    finSumNat (fun i => if p i then 1 else 0) = ((finList n).filter p).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat, finList, List.filter_cons]
    have hmap : ∀ (L : List (Fin n)), ((L.map Fin.succ).filter p).length = (L.filter (fun i => p i.succ)).length := by
      intro L
      induction L with
      | nil => rfl
      | cons a as ihL =>
        simp only [List.map_cons, List.filter_cons]
        cases p a.succ <;> simp [ihL]
    cases hp0 : p ⟨0, Nat.zero_lt_succ n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [hmap (finList n), ← ih (fun i => p i.succ)]
    · simp only [↓reduceIte, List.length_cons]
      rw [hmap (finList n), ← ih (fun i => p i.succ)]; omega

/-- Find the first index of `x` in `L`. -/
def listFindIdx {α : Type} [DecidableEq α] (x : α) : ∀ (L : List α), Option (Fin L.length)
  | [] => none
  | a :: as =>
    if a = x then some ⟨0, Nat.zero_lt_succ _⟩
    else (listFindIdx x as).map Fin.succ

theorem listFindIdx_some_get {α : Type} [DecidableEq α] :
    ∀ {x : α} {L : List α} {j : Fin L.length}, listFindIdx x L = some j → L[j] = x
  | _, [], j, _ => Fin.elim0 j
  | x, a :: as, j, h => by
    unfold listFindIdx at h
    by_cases hax : a = x
    · simp [hax] at h; subst h; simp [hax]
    · simp [hax] at h
      cases hf : listFindIdx x as with
      | none => rw [hf] at h; simp at h
      | some j' =>
        rw [hf] at h; simp at h; subst h
        exact listFindIdx_some_get (L := as) hf

theorem listFindIdx_none_not_mem {α : Type} [DecidableEq α] :
    ∀ {x : α} {L : List α}, listFindIdx x L = none → x ∉ L
  | _, [], _ => fun h => by cases h
  | x, a :: as, h => by
    unfold listFindIdx at h
    by_cases hax : a = x
    · simp [hax] at h
    · simp [hax] at h
      cases hf : listFindIdx x as with
      | none =>
        intro hm
        cases hm with
        | head => exact hax rfl
        | tail _ ht => exact listFindIdx_none_not_mem hf ht
      | some j' => rw [hf] at h; simp at h

/-- Strict pairwise distinctness for lists of `Fin n`. -/
def NoDupL {α : Type} : List α → Prop
  | [] => True
  | a :: as => a ∉ as ∧ NoDupL as

theorem nodupL_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {L : List α}, NoDupL L → NoDupL (L.map f)
  | [], _ => trivial
  | a :: as, ⟨hni, hnd⟩ => by
    refine ⟨?_, nodupL_map_inj hinj hnd⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    exact hni ((hinj b a hfb) ▸ hb)

theorem nodupL_finList : ∀ n : Nat, NoDupL (finList n)
  | 0 => trivial
  | n + 1 => by
    refine ⟨?_, nodupL_map_inj (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [Fin.succ] at this; exact this)) (nodupL_finList n)⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, _, hb⟩
    have := congrArg Fin.val hb; simp [Fin.succ] at this

theorem nodupL_filter {α : Type} (p : α → Bool) :
    ∀ {L : List α}, NoDupL L → NoDupL (L.filter p)
  | [], _ => trivial
  | a :: as, ⟨hni, hnd⟩ => by
    simp only [List.filter_cons]
    cases p a
    · exact nodupL_filter p hnd
    · refine ⟨?_, nodupL_filter p hnd⟩
      intro hm
      exact hni (List.mem_filter.mp hm).1

theorem listFindIdx_getElem_of_nodupL {α : Type} [DecidableEq α] :
    ∀ {L : List α}, NoDupL L → ∀ (j : Fin L.length), listFindIdx L[j] L = some j
  | [], _, j => Fin.elim0 j
  | a :: as, ⟨hni, hnd⟩, ⟨0, _⟩ => by
    unfold listFindIdx; simp
  | a :: as, ⟨hni, hnd⟩, ⟨k + 1, hk⟩ => by
    have hk' : k < as.length := by simp at hk; omega
    have hne : a ≠ as[k]'hk' := fun heq => hni (heq ▸ List.getElem_mem _)
    change listFindIdx (as[k]'hk') (a :: as) = some (Fin.succ ⟨k, hk'⟩)
    unfold listFindIdx
    simp only [hne, ↓reduceIte]
    have hrec : listFindIdx (as[k]'hk') as = some ⟨k, hk'⟩ := listFindIdx_getElem_of_nodupL hnd ⟨k, hk'⟩
    rw [hrec]; rfl

/-- Helper: pick a minimum ratio `w j / (-v j)` among all `j : Fin p` with `v j < 0`. -/
theorem exists_min_neg_ratio :
    ∀ {p : Nat} (w : Fin p → Nat) (v : Fin p → Int),
      (∃ j : Fin p, v j < 0) →
      ∃ jStar : Fin p, v jStar < 0 ∧
        ∀ j : Fin p, v j < 0 → (w jStar : Int) * (-v j) ≤ (w j : Int) * (-v jStar)
  | 0, _, _, ⟨j, _⟩ => Fin.elim0 j
  | p + 1, w, v, hex => by
    by_cases htail : ∃ j : Fin p, v j.succ < 0
    · rcases exists_min_neg_ratio (fun j => w j.succ) (fun j => v j.succ) htail with
        ⟨j1, hj1neg, hj1min⟩
      by_cases h0 : v ⟨0, Nat.zero_lt_succ p⟩ < 0
      · by_cases hcmp : (w ⟨0, Nat.zero_lt_succ p⟩ : Int) * (-v j1.succ) ≤
                        (w j1.succ : Int) * (-v ⟨0, Nat.zero_lt_succ p⟩)
        · refine ⟨⟨0, Nat.zero_lt_succ p⟩, h0, ?_⟩
          intro j hj
          rcases j with ⟨_ | k, hk⟩
          · exact Int.le_refl _
          · have hk' : k < p := by omega
            have hjs : (⟨k + 1, hk⟩ : Fin (p + 1)) = Fin.succ ⟨k, hk'⟩ := rfl
            rw [hjs] at hj ⊢
            have h2 := hj1min ⟨k, hk'⟩ hj
            have hpos : 0 < -v j1.succ := by omega
            have hmul1 := Int.mul_le_mul_of_nonneg_right hcmp (show 0 ≤ -v (Fin.succ ⟨k, hk'⟩) by omega)
            have hmul2 := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ -v ⟨0, Nat.zero_lt_succ p⟩ by omega)
            have hchain : (w ⟨0, Nat.zero_lt_succ p⟩ : Int) * (-v (Fin.succ ⟨k, hk'⟩)) * (-v j1.succ) ≤
                          (w (Fin.succ ⟨k, hk'⟩) : Int) * (-v ⟨0, Nat.zero_lt_succ p⟩) * (-v j1.succ) := by
              have e1 : (w ⟨0, Nat.zero_lt_succ p⟩ : Int) * (-v j1.succ) * (-v (Fin.succ ⟨k, hk'⟩)) =
                        (w ⟨0, Nat.zero_lt_succ p⟩ : Int) * (-v (Fin.succ ⟨k, hk'⟩)) * (-v j1.succ) := Int.mul_right_comm _ _ _
              have e2 : (w j1.succ : Int) * (-v ⟨0, Nat.zero_lt_succ p⟩) * (-v (Fin.succ ⟨k, hk'⟩)) =
                        (w j1.succ : Int) * (-v (Fin.succ ⟨k, hk'⟩)) * (-v ⟨0, Nat.zero_lt_succ p⟩) := Int.mul_right_comm _ _ _
              have e3 : (w (Fin.succ ⟨k, hk'⟩) : Int) * (-v j1.succ) * (-v ⟨0, Nat.zero_lt_succ p⟩) =
                        (w (Fin.succ ⟨k, hk'⟩) : Int) * (-v ⟨0, Nat.zero_lt_succ p⟩) * (-v j1.succ) := Int.mul_right_comm _ _ _
              omega
            exact Int.le_of_mul_le_mul_right hchain hpos
        · refine ⟨j1.succ, hj1neg, ?_⟩
          intro j hj
          rcases j with ⟨_ | k, hk⟩
          · omega
          · exact hj1min ⟨k, by omega⟩ hj
      · refine ⟨j1.succ, hj1neg, ?_⟩
        intro j hj
        rcases j with ⟨_ | k, hk⟩
        · exact absurd hj h0
        · exact hj1min ⟨k, by omega⟩ hj
    · have h0 : v ⟨0, Nat.zero_lt_succ p⟩ < 0 := by
        rcases hex with ⟨j, hj⟩
        cases hval : j.val with
        | zero => have : j = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext hval; rw [← this]; exact hj
        | succ k =>
          have : j = Fin.succ ⟨k, by omega⟩ := Fin.ext (by simp [Fin.succ, hval])
          exact absurd ⟨⟨k, by omega⟩, this ▸ hj⟩ htail
      refine ⟨⟨0, Nat.zero_lt_succ p⟩, h0, ?_⟩
      intro j hj
      cases hval : j.val with
      | zero => have : j = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext hval; subst this; exact Int.le_refl _
      | succ k =>
        have : j = Fin.succ ⟨k, by omega⟩ := Fin.ext (by simp [Fin.succ, hval])
        exact absurd ⟨⟨k, by omega⟩, this ▸ hj⟩ htail

theorem exists_neg_of_finSumInt_eq_zero :
    ∀ {n : Nat} (v : Fin n → Int),
      finSumInt v = 0 → (∃ j : Fin n, v j ≠ 0) → ∃ j : Fin n, v j < 0
  | 0, _, _, ⟨j, _⟩ => Fin.elim0 j
  | n + 1, v, hsum, hnz => by
    by_cases hneg : ∃ j : Fin (n + 1), v j < 0
    · exact hneg
    · exfalso
      have hnn : ∀ j : Fin (n + 1), 0 ≤ v j := fun j =>
        Classical.byContradiction (fun h => hneg ⟨j, by omega⟩)
      have hall0 : ∀ {m : Nat} (f : Fin m → Int), (∀ j, 0 ≤ f j) → finSumInt f = 0 → ∀ j, f j = 0 := by
        intro m
        induction m with
        | zero => intro _ _ _ j; exact Fin.elim0 j
        | succ m ihm =>
          intro f hf hs j
          have h0 := hf ⟨0, Nat.zero_lt_succ m⟩
          have hnn_all : ∀ {r : Nat} (g : Fin r → Int), (∀ i, 0 ≤ g i) → 0 ≤ finSumInt g := by
            intro r; induction r with
            | zero => intro _ _; exact Int.le_refl 0
            | succ r ihr =>
              intro g hg; unfold finSumInt
              have a := hg ⟨0, Nat.zero_lt_succ r⟩
              have b := ihr (fun i => g i.succ) (fun i => hg i.succ)
              omega
          have hr_nn : 0 ≤ finSumInt (fun k : Fin m => f k.succ) := hnn_all _ (fun k => hf k.succ)
          unfold finSumInt at hs
          have hf0 : f ⟨0, Nat.zero_lt_succ m⟩ = 0 := by omega
          have hfr : finSumInt (fun k : Fin m => f k.succ) = 0 := by omega
          cases hval : j.val with
          | zero => have : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hval; rw [this]; exact hf0
          | succ k =>
            have : j = Fin.succ ⟨k, by omega⟩ := Fin.ext (by simp [Fin.succ, hval])
            rw [this]; exact ihm (fun i => f i.succ) (fun i => hf i.succ) hfr ⟨k, by omega⟩
      rcases hnz with ⟨j, hj⟩
      exact hj (hall0 v hnn hsum j)

/-- **Step 3A — Support Reduction Theorem:** Given any rational piece allocation `(D, W)` with `0 < D`,
there exists `(D', W')` with `0 < D'`, identical cell sums and strict bin-load bounds `< D' * (T + 1)`,
such that the total residual count `∑_{c < 6} (cellSizes c - cellSum c (W' / D')) ≤ B - 1`. -/
theorem support_reduce {N B T : Nat} (hB : 1 ≤ B) (cellOf : Fin N → Fin 6) (maskOf : Fin N → Nat)
    (cellSizes : Fin 6 → Nat) :
    ∀ (K : Nat) (D : Nat) (W : Fin N → Nat),
      finSumNat (fun i => if 0 < W i then 1 else 0) = K →
      0 < D →
      (∀ c : Fin 6, finSumNat (fun i => if cellOf i = c then W i else 0) = D * cellSizes c) →
      (∀ b : Nat, b < B → finSumNat (fun i => if bitSet (maskOf i) b then W i else 0) < D * (T + 1)) →
      ∃ (D' : Nat) (W' : Fin N → Nat),
        0 < D' ∧
        (∀ c : Fin 6, finSumNat (fun i => if cellOf i = c then W' i else 0) = D' * cellSizes c) ∧
        (∀ b : Nat, b < B → finSumNat (fun i => if bitSet (maskOf i) b then W' i else 0) < D' * (T + 1)) ∧
        finSumNat (fun c : Fin 6 => cellSizes c - finSumNat (fun i => if cellOf i = c then W' i / D' else 0)) ≤ B - 1 := by
  intro K
  induction K using Nat.strongRecOn with
  | ind K ih =>
    intro D W hK hD hCells hBins
    let posP : Fin N → Bool := fun i => decide (0 < W i)
    let posL : List (Fin N) := (finList N).filter posP
    have hposLen : posL.length = K := by
      have h1 := finSumNat_eq_length_filter posP
      have heq : finSumNat (fun i => if posP i then 1 else 0) = finSumNat (fun i => if 0 < W i then 1 else 0) := by
        apply finSumNat_congr; intro i; by_cases h : 0 < W i <;> simp [posP, h]
      exact h1.symm.trans (heq.trans hK)
    let actP : Fin 6 → Bool := fun c => posL.any (fun i => decide (cellOf i = c))
    let actL : List (Fin 6) := (finList 6).filter actP
    let g := actL.length
    by_cases hred : posL.length ≤ g + B - 1
    · -- Already reduced: prove total residual ≤ posL.length - g ≤ B - 1!
      refine ⟨D, W, hD, hCells, hBins, ?_⟩
      -- For each cell `c`, `q_c + act_c ≤ posInCell c`, where `act_c = if actP c then 1 else 0`!
      have hcell_res : ∀ c : Fin 6,
          (cellSizes c - finSumNat (fun i => if cellOf i = c then W i / D else 0)) +
          (if actP c then 1 else 0) ≤
          finSumNat (fun i => if cellOf i = c ∧ 0 < W i then 1 else 0) := by
        intro c
        let flSum := finSumNat (fun i => if cellOf i = c then W i / D else 0)
        let remSum := finSumNat (fun i => if cellOf i = c then W i % D else 0)
        let posC := finSumNat (fun i => if cellOf i = c ∧ 0 < W i then 1 else 0)
        have hdecomp : D * flSum + remSum = D * cellSizes c := by
          rw [← hCells c, ← finSumNat_mul_left, ← finSumNat_add]
          apply finSumNat_congr; intro i
          by_cases hic : cellOf i = c
          · simp only [hic, ↓reduceIte]
            exact Nat.div_add_mod (W i) D
          · simp [hic]
        have hfl_le : flSum ≤ cellSizes c := by
          have : D * flSum ≤ D * cellSizes c := by omega
          exact Nat.le_of_mul_le_mul_left this hD
        have hqD : D * (cellSizes c - flSum) = remSum := by
          have : D * flSum + D * (cellSizes c - flSum) = D * cellSizes c := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hfl_le]
          omega
        by_cases hact : actP c = true
        · have hrem_lt : remSum < D * posC := by
            -- Since actP c = true, there is at least one i with cellOf i = c and 0 < W i!
            rcases List.any_eq_true.mp hact with ⟨i0, hi0_mem, hi0_eq⟩
            have hi0_pos : 0 < W i0 := of_decide_eq_true (List.mem_filter.mp hi0_mem).2
            have hi0_c : cellOf i0 = c := of_decide_eq_true hi0_eq
            have hDposC : D * posC = finSumNat (fun i => if cellOf i = c ∧ 0 < W i then D else 0) := by
              rw [← finSumNat_mul_left]
              apply finSumNat_congr; intro i; split <;> simp
            rw [hDposC]
            apply finSumNat_lt_of_le_exists_lt
            · intro i
              by_cases hic : cellOf i = c
              · by_cases hwi : 0 < W i
                · simp only [hic, hwi, and_self, ↓reduceIte]
                  exact Nat.le_of_lt (Nat.mod_lt (W i) hD)
                · have hwi0 : W i = 0 := by omega
                  simp [hic, hwi0]
              · simp [hic]
            · refine ⟨i0, ?_⟩
              simp only [hi0_c, hi0_pos, and_self, ↓reduceIte]
              exact Nat.mod_lt (W i0) hD
          have hq_lt : cellSizes c - flSum < posC :=
            Nat.lt_of_mul_lt_mul_left (hqD.symm ▸ hrem_lt)
          simp only [hact, ↓reduceIte]
          omega
        · have hact_f : actP c = false := by cases h : actP c <;> simp_all
          have hrem0 : remSum = 0 := by
            apply (finSumNat_eq_zero_iff _).mpr
            intro i
            by_cases hic : cellOf i = c
            · by_cases hwi : 0 < W i
              · exfalso
                have hi_posL : i ∈ posL := List.mem_filter.mpr ⟨mem_finList i, decide_eq_true hwi⟩
                have : actP c = true := List.any_eq_true.mpr ⟨i, hi_posL, decide_eq_true hic⟩
                rw [hact_f] at this; cases this
              · have hwi0 : W i = 0 := by omega
                simp [hic, hwi0]
            · simp [hic]
          have hq0 : cellSizes c - flSum = 0 := by
            have : D * (cellSizes c - flSum) = 0 := hqD.trans hrem0
            rcases Nat.mul_eq_zero.mp this with hd0 | h0
            · omega
            · exact h0
          dsimp only [flSum] at hq0
          simp only [hact_f, Bool.false_eq_true, ↓reduceIte, hq0]
          exact Nat.zero_le _
      have hsum_le := finSumNat_le hcell_res
      rw [finSumNat_add] at hsum_le
      have hact_sum : finSumNat (fun c : Fin 6 => if actP c then 1 else 0) = g :=
        finSumNat_eq_length_filter actP
      have hpos_sum : finSumNat (fun c : Fin 6 => finSumNat (fun i => if cellOf i = c ∧ 0 < W i then 1 else 0)) = K := by
        rw [finSumNat_swap, ← hK]
        apply finSumNat_congr; intro i
        by_cases hwi : 0 < W i
        · simp only [hwi, and_true, ↓reduceIte]
          exact finSumNat_ite_eq_left (cellOf i) (fun _ => 1)
        · simp only [hwi, and_false, ↓reduceIte]
          exact finSumNat_zero
      omega
    · -- Strictly overdetermined (`g + B - 1 < posL.length`): apply `exists_nonzero_int_kernel` and eliminate one positive piece!
      let m := g + B - 1
      have hmn : m < posL.length := by omega
      let A : Fin m → Fin posL.length → Int := fun r j =>
        if hr : r.val < g then
          if cellOf posL[j] = actL[r.val]'hr then 1 else 0
        else
          let b := r.val - g + 1
          (if bitSet (maskOf posL[j]) b then (1 : Int) else 0) -
          (if bitSet (maskOf posL[j]) 0 then (1 : Int) else 0)
      rcases exists_nonzero_int_kernel m posL.length hmn A with ⟨v0, hnz0, hker0⟩
      -- Choose sign `v` so `binDelta 0 v ≤ 0`!
      let d0 : Int := finSumInt (fun j : Fin posL.length => if bitSet (maskOf posL[j]) 0 then v0 j else 0)
      let v : Fin posL.length → Int := if 0 < d0 then fun j => -v0 j else v0
      have hv_nz : ∃ j : Fin posL.length, v j ≠ 0 := by
        rcases hnz0 with ⟨j, hj⟩
        refine ⟨j, ?_⟩
        by_cases hd0 : 0 < d0 <;> simp [v, hd0] <;> omega
      have hv_ker : ∀ r : Fin m, finSumInt (fun j => A r j * v j) = 0 := by
        intro r
        dsimp only [v]; split
        · have : finSumInt (fun j => A r j * (-v0 j)) = -(finSumInt (fun j => A r j * v0 j)) := by
            have := finSumInt_mul_left (-1) (fun j => A r j * v0 j)
            have h1 : finSumInt (fun j => A r j * (-v0 j)) = finSumInt (fun j => (-1) * (A r j * v0 j)) := by
              apply finSumInt_congr; intro j; rw [Int.mul_neg]; omega
            rw [h1, this]; omega
          rw [this, hker0 r]; rfl
        · exact hker0 r
      -- Cell sums of `v` are 0 for ALL `c : Fin 6`!
      have hv_cell0 : ∀ c : Fin 6, finSumInt (fun j : Fin posL.length => if cellOf posL[j] = c then v j else 0) = 0 := by
        intro c
        by_cases hact : actP c = true
        · have hc_mem : c ∈ actL := List.mem_filter.mpr ⟨mem_finList c, hact⟩
          cases hfind : listFindIdx c actL with
          | none => exact absurd hc_mem (listFindIdx_none_not_mem hfind)
          | some r0 =>
            have hr_lt : r0.val < m := by omega
            have hget : actL[r0.val]'r0.isLt = c := listFindIdx_some_get hfind
            have hk := hv_ker ⟨r0.val, hr_lt⟩
            have hcongr : finSumInt (fun j : Fin posL.length => if cellOf posL[j] = c then v j else 0) =
                          finSumInt (fun j : Fin posL.length => A ⟨r0.val, hr_lt⟩ j * v j) := by
              apply finSumInt_congr; intro j
              dsimp only [A]
              have hrg : r0.val < g := r0.isLt
              simp only [hrg, ↓reduceDIte, hget]
              by_cases hcj : cellOf posL[j] = c
              · rw [ite_eq_left_iff.mpr (fun h => absurd hcj h), ite_eq_left_iff.mpr (fun h => absurd hcj h), Int.one_mul]
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hcj), ite_eq_right_iff.mpr (fun h => absurd h hcj), Int.zero_mul]
            rw [hcongr, hk]
        · have hact_f : actP c = false := by cases h : actP c <;> simp_all
          have hall0 : finSumInt (fun j : Fin posL.length => if cellOf posL[j] = c then v j else 0) =
                       finSumInt (fun _ : Fin posL.length => (0 : Int)) := by
            apply finSumInt_congr; intro j
            have hne : cellOf posL[j.val] ≠ c := fun heq => by
              have : actP c = true := List.any_eq_true.mpr ⟨posL[j.val], List.getElem_mem _, decide_eq_true heq⟩
              rw [hact_f] at this; cases this
            rw [ite_eq_right_iff]; intro h; exact absurd h hne
          rw [hall0, finSumInt_zero]
      -- Total sum of `v` is 0, so `v` has a strictly negative entry!
      have hv_tot0 : finSumInt v = 0 := by
        -- Sum `hv_cell0 c` over all `c : Fin 6`!
        have hsum6 : ∀ j : Fin posL.length,
            v j = finSumInt (fun c : Fin 6 => if cellOf posL[j] = c then v j else 0) := by
          intro j
          exact (finSumInt_ite_eq_left (cellOf posL[j]) (v j)).symm
        rw [finSumInt_congr hsum6]
        -- Swap finSumInt over Fin posL.length and Fin 6!
        have hswap : ∀ {p1 p2 : Nat} (F : Fin p1 → Fin p2 → Int),
            finSumInt (fun j => finSumInt (fun c => F j c)) =
            finSumInt (fun c => finSumInt (fun j => F j c)) := by
          intro p1 p2 F
          induction p1 with
          | zero => change 0 = finSumInt (fun _ : Fin p2 => 0); rw [finSumInt_zero]
          | succ p1 ihp =>
            simp only [finSumInt]
            rw [ihp (fun j c => F j.succ c), ← finSumInt_add]
        rw [hswap, finSumInt_congr hv_cell0, finSumInt_zero]
      -- Bin deltas of `v` are all ≤ 0 for `b < B`!
      have hv_bin0 : finSumInt (fun j : Fin posL.length => if bitSet (maskOf posL[j]) 0 then v j else 0) ≤ 0 := by
        by_cases hd0 : 0 < d0
        · have heq : finSumInt (fun j : Fin posL.length => if bitSet (maskOf posL[j]) 0 then v j else 0) = -d0 := by
            have := finSumInt_mul_left (-1) (fun j : Fin posL.length => if bitSet (maskOf posL[j]) 0 then v0 j else 0)
            have h1 : finSumInt (fun j : Fin posL.length => if bitSet (maskOf posL[j]) 0 then v j else 0) =
                      finSumInt (fun j : Fin posL.length => (-1) * (if bitSet (maskOf posL[j]) 0 then v0 j else 0)) := by
              apply finSumInt_congr; intro j; simp only [v, hd0, ↓reduceIte]; split <;> omega
            rw [h1, this]; dsimp only [d0]; omega
          omega
        · have heq : finSumInt (fun j : Fin posL.length => if bitSet (maskOf posL[j]) 0 then v j else 0) = d0 := by
            apply finSumInt_congr; intro j; simp [v, hd0]
          omega
      have hv_bin_le : ∀ b : Nat, b < B →
          finSumInt (fun j : Fin posL.length => if bitSet (maskOf posL[j]) b then v j else 0) ≤ 0 := by
        intro b hb
        cases b with
        | zero => exact hv_bin0
        | succ b' =>
          have hr_lt : g + b' < m := by omega
          have hk := hv_ker ⟨g + b', hr_lt⟩
          have hdiff : finSumInt (fun j : Fin posL.length => A ⟨g + b', hr_lt⟩ j * v j) =
              finSumInt (fun j : Fin posL.length => if bitSet (maskOf posL[j]) (b' + 1) then v j else 0) -
              finSumInt (fun j : Fin posL.length => if bitSet (maskOf posL[j]) 0 then v j else 0) := by
            rw [← finSumInt_sub]
            apply finSumInt_congr; intro j
            dsimp only [A]
            have hng : ¬ (g + b' < g) := by omega
            have hsub : g + b' - g + 1 = b' + 1 := by omega
            simp only [hng, ↓reduceDIte, hsub]
            cases bitSet (maskOf posL[j]) (b' + 1) <;> cases bitSet (maskOf posL[j]) 0 <;> simp <;> omega
          omega
      -- Pick `jStar` minimizing `W (posL[j]) / (-v j)` over `v j < 0`!
      have hex_neg : ∃ j : Fin posL.length, v j < 0 := exists_neg_of_finSumInt_eq_zero v hv_tot0 hv_nz
      rcases exists_min_neg_ratio (fun j : Fin posL.length => W posL[j]) v hex_neg with
        ⟨jStar, hjStar_neg, hjStar_min⟩
      have hW_pos : ∀ j : Fin posL.length, 0 < W posL[j] := fun j =>
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem j.isLt)).2
      let qInt : Int := -v jStar
      let q : Nat := qInt.toNat
      let u : Nat := W posL[jStar]
      have hq_pos : 0 < q := by dsimp only [q, qInt]; omega
      have hq_cast : (q : Int) = qInt := Int.toNat_of_nonneg (by dsimp only [qInt]; omega)
      have hu_pos : 0 < u := hW_pos jStar
      let D' : Nat := q * D
      have hD'_pos : 0 < D' := Nat.mul_pos hq_pos hD
      -- Extend `v` to `vFull : Fin N → Int` (0 outside `posL`)
      have hnd_posL : NoDupL posL := nodupL_filter posP (nodupL_finList N)
      let vFull : Fin N → Int := fun i =>
        match listFindIdx i posL with
        | none => 0
        | some j => v j
      have hvFull_get : ∀ j : Fin posL.length, vFull posL[j] = v j := by
        intro j; dsimp only [vFull]; rw [listFindIdx_getElem_of_nodupL hnd_posL j]
      have hvFull_zero : ∀ i : Fin N, posP i = false → vFull i = 0 := by
        intro i hpf
        dsimp only [vFull]
        cases hf : listFindIdx i posL with
        | none => rfl
        | some j =>
          have heq := listFindIdx_some_get hf
          have hpt : posP i = true := (List.mem_filter.mp (heq ▸ List.getElem_mem j.isLt)).2
          rw [hpf] at hpt; cases hpt
      have hW'_nn : ∀ i : Fin N, 0 ≤ (q : Int) * (W i : Int) + (u : Int) * vFull i := by
        intro i
        dsimp only [vFull]
        cases hf : listFindIdx i posL with
        | none => exact Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (by simp)
        | some j =>
          have heq : posL[j] = i := listFindIdx_some_get hf
          by_cases hneg : v j < 0
          · have hmin := hjStar_min j hneg
            rw [heq] at hmin
            rw [hq_cast]
            have h1 : (u : Int) * (-v j) ≤ (W i : Int) * qInt := hmin
            have h2 : qInt * (W i : Int) = (W i : Int) * qInt := Int.mul_comm _ _
            have h3 : (u : Int) * v j = -((u : Int) * (-v j)) := by rw [Int.mul_neg, Int.neg_neg]
            dsimp only at *
            omega
          · have hvnn : 0 ≤ v j := by omega
            exact Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) hvnn)
      let W' : Fin N → Nat := fun i => ((q : Int) * (W i : Int) + (u : Int) * vFull i).toNat
      have hW'_cast : ∀ i : Fin N, (W' i : Int) = (q : Int) * (W i : Int) + (u : Int) * vFull i :=
        fun i => Int.toNat_of_nonneg (hW'_nn i)
      -- Helper connecting `finSumInt` on `Fin N` to `finSumInt` on `Fin posL.length`
      have hlift : ∀ (f : Fin N → Int), (∀ i, posP i = false → f i = 0) →
          finSumInt f = finSumInt (fun j : Fin posL.length => f posL[j]) := by
        intro f hf0
        rw [finSumInt_eq_listSumInt_finList, finSumInt_getElem]
        exact (listSumInt_filter_eq (finList N) posP f (fun x _ => hf0 x)).symm
      -- Cell sums preserved!
      have hCells' : ∀ c : Fin 6, finSumNat (fun i => if cellOf i = c then W' i else 0) = D' * cellSizes c := by
        intro c
        suffices hI : ((finSumNat (fun i => if cellOf i = c then W' i else 0) : Nat) : Int) = ((D' * cellSizes c : Nat) : Int) by
          omega
        rw [finSumNat_cast_int]
        have h1 : finSumInt (fun i : Fin N => ((if cellOf i = c then W' i else 0 : Nat) : Int)) =
            (q : Int) * finSumInt (fun i : Fin N => ((if cellOf i = c then W i else 0 : Nat) : Int)) +
            (u : Int) * finSumInt (fun i : Fin N => if cellOf i = c then vFull i else 0) := by
          rw [← finSumInt_mul_left, ← finSumInt_mul_left, ← finSumInt_add]
          apply finSumInt_congr; intro i
          by_cases hic : cellOf i = c
          · simp only [hic, ↓reduceIte]; exact hW'_cast i
          · simp [hic]
        have h2 : finSumInt (fun i : Fin N => if cellOf i = c then vFull i else 0) = 0 := by
          rw [hlift _ (fun i hpf => by split <;> simp [hvFull_zero i hpf])]
          have hc2 : finSumInt (fun j : Fin posL.length => if cellOf posL[j] = c then vFull posL[j] else 0) =
                     finSumInt (fun j : Fin posL.length => if cellOf posL[j] = c then v j else 0) :=
            finSumInt_congr (fun j => by rw [hvFull_get j])
          rw [hc2]; exact hv_cell0 c
        rw [h1, h2, ← finSumNat_cast_int, hCells c]
        simp only [Int.mul_zero, Int.add_zero, D', Int.natCast_mul, Int.mul_assoc]
      -- Bin loads strictly `< D' * (T + 1)`!
      have hBins' : ∀ b : Nat, b < B → finSumNat (fun i => if bitSet (maskOf i) b then W' i else 0) < D' * (T + 1) := by
        intro b hb
        suffices hI : ((finSumNat (fun i => if bitSet (maskOf i) b then W' i else 0) : Nat) : Int) < ((D' * (T + 1) : Nat) : Int) by
          omega
        rw [finSumNat_cast_int]
        have h1 : finSumInt (fun i : Fin N => ((if bitSet (maskOf i) b then W' i else 0 : Nat) : Int)) =
            (q : Int) * finSumInt (fun i : Fin N => ((if bitSet (maskOf i) b then W i else 0 : Nat) : Int)) +
            (u : Int) * finSumInt (fun i : Fin N => if bitSet (maskOf i) b then vFull i else 0) := by
          rw [← finSumInt_mul_left, ← finSumInt_mul_left, ← finSumInt_add]
          apply finSumInt_congr; intro i
          by_cases hbi : bitSet (maskOf i) b = true
          · simp only [hbi, ↓reduceIte]; exact hW'_cast i
          · simp [hbi]
        have h2 : finSumInt (fun i : Fin N => if bitSet (maskOf i) b then vFull i else 0) ≤ 0 := by
          rw [hlift _ (fun i hpf => by split <;> simp [hvFull_zero i hpf])]
          have hc2 : finSumInt (fun j : Fin posL.length => if bitSet (maskOf posL[j]) b then vFull posL[j] else 0) =
                     finSumInt (fun j : Fin posL.length => if bitSet (maskOf posL[j]) b then v j else 0) :=
            finSumInt_congr (fun j => by rw [hvFull_get j])
          rw [hc2]; exact hv_bin_le b hb
        have h3 : (u : Int) * finSumInt (fun i : Fin N => if bitSet (maskOf i) b then vFull i else 0) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h2
        have h4 : (q : Int) * ((finSumNat (fun i => if bitSet (maskOf i) b then W i else 0) : Nat) : Int) <
                  (q : Int) * ((D * (T + 1) : Nat) : Int) :=
          Int.mul_lt_mul_of_pos_left (by have := hBins b hb; omega) (by omega)
        rw [h1, ← finSumNat_cast_int]
        have hD'eq : ((D' * (T + 1) : Nat) : Int) = (q : Int) * ((D * (T + 1) : Nat) : Int) := by
          simp only [D', Int.natCast_mul, Int.mul_assoc]
        omega
      -- Positive count strictly decreased (`W' posL[jStar] = 0` while `W posL[jStar] > 0`)!
      have hK'lt : finSumNat (fun i => if 0 < W' i then 1 else 0) < K := by
        rw [← hK]
        apply finSumNat_lt_of_le_exists_lt
        · intro i
          by_cases hwi : 0 < W i
          · simp [hwi]; split <;> omega
          · have hwi0 : W i = 0 := by omega
            have hpf : posP i = false := by dsimp only [posP]; simp [hwi]
            have hW'0 : W' i = 0 := by
              have hc := hW'_cast i
              rw [hwi0, hvFull_zero i hpf] at hc; simp at hc; omega
            simp [hwi, hW'0]
        · refine ⟨posL[jStar], ?_⟩
          have hposS : 0 < W posL[jStar] := hW_pos jStar
          have hW'S : W' posL[jStar] = 0 := by
            have hc := hW'_cast posL[jStar]
            rw [hvFull_get jStar, hq_cast] at hc
            dsimp only [qInt, u] at hc
            have h0 : (-v jStar) * (W posL[jStar] : Int) + (W posL[jStar] : Int) * v jStar = 0 := by
              rw [Int.neg_mul, Int.mul_comm (W posL[jStar] : Int) (v jStar)]
              omega
            omega
          change (if 0 < W' posL[jStar] then 1 else 0) < (if 0 < W posL[jStar] then 1 else 0)
          simp only [hW'S, Nat.lt_irrefl, ↓reduceIte, hposS]
          exact Nat.zero_lt_one
      exact ih (finSumNat (fun i => if 0 < W' i then 1 else 0)) hK'lt D' W' rfl hD'_pos hCells' hBins'

/-- All weighted outcome lists for independent residual draws from cells `draws : List (Fin 6)`. -/
def allChoices {N : Nat} (cellOf : Fin N → Fin 6) (rem : Fin N → Nat) :
    List (Fin 6) → List (List (Fin N) × Nat)
  | [] => [([], 1)]
  | c :: cs =>
    (finList N).flatMap fun i =>
      if cellOf i = c then
        (allChoices cellOf rem cs).map fun (ch, wt) => (i :: ch, rem i * wt)
      else []

def sumPairWts {α : Type} : List (α × Nat) → Nat
  | [] => 0
  | (_, w) :: rs => w + sumPairWts rs

def hitsBin {N : Nat} (maskOf : Fin N → Nat) (b : Nat) : List (Fin N) → Nat
  | [] => 0
  | i :: is => (if bitSet (maskOf i) b then 1 else 0) + hitsBin maskOf b is

def countEqL {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | a :: as => (if a = x then 1 else 0) + countEqL x as

theorem sumPairWts_append {α : Type} :
    ∀ (xs ys : List (α × Nat)), sumPairWts (xs ++ ys) = sumPairWts xs + sumPairWts ys
  | [], _ => by simp [sumPairWts]
  | (_, w) :: xs, ys => by simp [sumPairWts, sumPairWts_append xs ys]; omega

theorem sumPairWts_map_mul {α β : Type} (f : α → β) (k : Nat) :
    ∀ (xs : List (α × Nat)), sumPairWts (xs.map fun (a, w) => (f a, k * w)) = k * sumPairWts xs
  | [] => by simp [sumPairWts]
  | (_, w) :: xs => by simp [sumPairWts, sumPairWts_map_mul f k xs, Nat.mul_add]

theorem sumPairWts_filter_union_le {α : Type} (p q : α → Bool) :
    ∀ (xs : List (α × Nat)),
      sumPairWts (xs.filter fun x => p x.1 || q x.1) ≤
      sumPairWts (xs.filter fun x => p x.1) + sumPairWts (xs.filter fun x => q x.1)
  | [] => Nat.le_refl 0
  | (a, w) :: xs => by
    have ih := sumPairWts_filter_union_le p q xs
    simp only [List.filter_cons]
    cases p a <;> cases q a <;> simp [sumPairWts] <;> omega

theorem exists_good_of_sumPairWts_lt {α : Type} (bad : α → Bool) :
    ∀ (xs : List (α × Nat)),
      sumPairWts (xs.filter fun x => bad x.1) < sumPairWts xs →
      ∃ p ∈ xs, bad p.1 = false ∧ 0 < p.2
  | [], h => by simp [sumPairWts] at h
  | (a, w) :: xs, h => by
    by_cases hba : bad a = false
    · by_cases hw : 0 < w
      · exact ⟨(a, w), List.Mem.head _, hba, hw⟩
      · have hw0 : w = 0 := by omega
        simp only [List.filter_cons, hba, Bool.false_eq_true, ↓reduceIte, sumPairWts, hw0, Nat.zero_add] at h
        rcases exists_good_of_sumPairWts_lt bad xs h with ⟨p, hp, hbp, hwp⟩
        exact ⟨p, List.Mem.tail _ hp, hbp, hwp⟩
    · have hbt : bad a = true := by cases h' : bad a <;> simp_all
      simp only [List.filter_cons, hbt, ↓reduceIte, sumPairWts] at h
      have h' : sumPairWts (xs.filter fun x => bad x.1) < sumPairWts xs := by omega
      rcases exists_good_of_sumPairWts_lt bad xs h' with ⟨p, hp, hbp, hwp⟩
      exact ⟨p, List.Mem.tail _ hp, hbp, hwp⟩

theorem sumPairWts_flatMap_finList {N : Nat} {α : Type} (F : Fin N → List (α × Nat)) :
    sumPairWts ((finList N).flatMap F) = finSumNat (fun i => sumPairWts (F i)) := by
  have haux : ∀ (L : List (Fin N)),
      sumPairWts (L.flatMap F) = sumNat (L.map fun i => sumPairWts (F i)) := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, sumPairWts_append, sumNat, ih]
  rw [haux]
  exact sumNat_map_finList (fun i => sumPairWts (F i))

theorem sumPairWts_allChoices {N : Nat} (cellOf : Fin N → Fin 6) (rem : Fin N → Nat) :
    ∀ (draws : List (Fin 6)),
      sumPairWts (allChoices cellOf rem draws) =
      prodDen (draws.map fun c => (0, finSumNat (fun i => if cellOf i = c then rem i else 0)))
  | [] => rfl
  | c :: cs => by
    unfold allChoices
    rw [sumPairWts_flatMap_finList]
    have hcongr : finSumNat (fun i => sumPairWts (if cellOf i = c then
        (allChoices cellOf rem cs).map (fun (ch, wt) => (i :: ch, rem i * wt)) else [])) =
        finSumNat (fun i => (if cellOf i = c then rem i else 0) * sumPairWts (allChoices cellOf rem cs)) := by
      apply finSumNat_congr; intro i
      by_cases hic : cellOf i = c
      · simp only [hic, ↓reduceIte]; exact sumPairWts_map_mul (fun ch => i :: ch) (rem i) _
      · simp [hic, sumPairWts]
    rw [hcongr]
    have hfactor : ∀ {n : Nat} (f : Fin n → Nat) (k : Nat),
        finSumNat (fun i => f i * k) = finSumNat f * k := by
      intro n f k
      rw [Nat.mul_comm, ← finSumNat_mul_left]
      exact finSumNat_congr (fun i => Nat.mul_comm _ _)
    rw [hfactor, sumPairWts_allChoices cellOf rem cs]
    rfl

theorem sumPairWts_allChoices_filter_bin {N : Nat} (cellOf : Fin N → Fin 6)
    (maskOf : Fin N → Nat) (rem : Fin N → Nat) (b : Nat) :
    ∀ (t : Nat) (draws : List (Fin 6)),
      sumPairWts ((allChoices cellOf rem draws).filter fun p => decide (t ≤ hitsBin maskOf b p.1)) =
      bernTailNum t (draws.map fun c =>
        (finSumNat (fun i => if cellOf i = c ∧ bitSet (maskOf i) b then rem i else 0),
         finSumNat (fun i => if cellOf i = c then rem i else 0)))
  | 0, draws => by
    have hall : (allChoices cellOf rem draws).filter (fun p => decide (0 ≤ hitsBin maskOf b p.1)) =
                allChoices cellOf rem draws := by
      apply List.filter_eq_self.mpr; intro _ _; simp
    rw [hall, sumPairWts_allChoices]
    unfold bernTailNum
    -- prodDen depends only on `.2`!
    clear hall
    induction draws with
    | nil => rfl
    | cons c cs ih => simp [prodDen, ih]
  | _ + 1, [] => by simp [allChoices, hitsBin, sumPairWts, bernTailNum]
  | t + 1, c :: cs => by
    unfold allChoices
    have hff : ∀ {α β : Type} (L : List α) (F : α → List β) (p : β → Bool),
        (L.flatMap F).filter p = L.flatMap (fun a => (F a).filter p) := by
      intro α β L F p
      induction L with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, List.filter_append, ih]
    rw [hff, sumPairWts_flatMap_finList]
    let R_c := finSumNat (fun i => if cellOf i = c then rem i else 0)
    let hit_c := finSumNat (fun i => if cellOf i = c ∧ bitSet (maskOf i) b then rem i else 0)
    let miss_c := finSumNat (fun i => if cellOf i = c ∧ bitSet (maskOf i) b = false then rem i else 0)
    have hsplit_c : hit_c + miss_c = R_c := by
      dsimp only [hit_c, miss_c, R_c]
      rw [← finSumNat_add]
      apply finSumNat_congr; intro i
      by_cases hic : cellOf i = c
      · cases bitSet (maskOf i) b <;> simp [hic]
      · simp [hic]
    have hmiss_eq : R_c - hit_c = miss_c := by omega
    let fMap := fun (i : Fin N) (p : List (Fin N) × Nat) => (i :: p.1, rem i * p.2)
    have hcongr : finSumNat (fun i => sumPairWts ((if cellOf i = c then
        (allChoices cellOf rem cs).map (fun (ch, wt) => (i :: ch, rem i * wt)) else []).filter
          fun p => decide (t + 1 ≤ hitsBin maskOf b p.1))) =
      finSumNat (fun i =>
        (if cellOf i = c ∧ bitSet (maskOf i) b then rem i else 0) *
          sumPairWts ((allChoices cellOf rem cs).filter fun p => decide (t ≤ hitsBin maskOf b p.1)) +
        (if cellOf i = c ∧ bitSet (maskOf i) b = false then rem i else 0) *
          sumPairWts ((allChoices cellOf rem cs).filter fun p => decide (t + 1 ≤ hitsBin maskOf b p.1))) := by
      apply finSumNat_congr; intro i
      by_cases hic : cellOf i = c
      · cases hbi : bitSet (maskOf i) b
        · simp only [hic, Bool.false_eq_true, and_false, ↓reduceIte, Nat.zero_mul, Nat.zero_add, and_self]
          have hfilt : ((allChoices cellOf rem cs).map fun (ch, wt) => (i :: ch, rem i * wt)).filter
              (fun p => decide (t + 1 ≤ hitsBin maskOf b p.1)) =
              ((allChoices cellOf rem cs).filter fun p => decide (t + 1 ≤ hitsBin maskOf b p.1)).map
                fun (ch, wt) => (i :: ch, rem i * wt) := by
            rw [List.filter_map]; congr 1; congr 1
            funext ⟨ch, wt⟩; simp [hitsBin, hbi]
          rw [hfilt]
          exact sumPairWts_map_mul (fun ch => i :: ch) (rem i) _
        · simp only [hic, and_self, ↓reduceIte, Bool.true_eq_false, and_false, Nat.zero_mul, Nat.add_zero]
          have hfilt : ((allChoices cellOf rem cs).map fun (ch, wt) => (i :: ch, rem i * wt)).filter
              (fun p => decide (t + 1 ≤ hitsBin maskOf b p.1)) =
              ((allChoices cellOf rem cs).filter fun p => decide (t ≤ hitsBin maskOf b p.1)).map
                fun (ch, wt) => (i :: ch, rem i * wt) := by
            rw [List.filter_map]; congr 1; congr 1
            funext ⟨ch, wt⟩; simp only [Function.comp, hitsBin, hbi, ↓reduceIte]
            by_cases h : t ≤ hitsBin maskOf b ch <;> simp [h] <;> omega
          rw [hfilt]
          exact sumPairWts_map_mul (fun ch => i :: ch) (rem i) _
      · simp [hic, sumPairWts]
    rw [hcongr, finSumNat_add]
    have hfactor : ∀ {n : Nat} (f : Fin n → Nat) (k : Nat),
        finSumNat (fun i => f i * k) = finSumNat f * k := by
      intro n f k
      rw [Nat.mul_comm, ← finSumNat_mul_left]
      exact finSumNat_congr (fun i => Nat.mul_comm _ _)
    rw [hfactor, hfactor]
    rw [sumPairWts_allChoices_filter_bin cellOf maskOf rem b t cs,
        sumPairWts_allChoices_filter_bin cellOf maskOf rem b (t + 1) cs]
    simp only [List.map_cons, bernTailNum]
    dsimp only [hit_c, miss_c, R_c] at hmiss_eq
    rw [← hmiss_eq]

theorem mem_allChoices_cellCounts {N : Nat} (cellOf : Fin N → Fin 6) (rem : Fin N → Nat) :
    ∀ (draws : List (Fin 6)) (ch : List (Fin N)) (wt : Nat),
      (ch, wt) ∈ allChoices cellOf rem draws →
      ∀ c : Fin 6, finSumNat (fun i => if cellOf i = c then countEqL i ch else 0) = countEqL c draws
  | [], ch, wt, hm, c => by
    simp [allChoices] at hm
    rcases hm with ⟨rfl, _⟩
    simp only [countEqL]
    exact (finSumNat_eq_zero_iff _).mpr (fun i => by split <;> rfl)
  | c0 :: cs, ch, wt, hm, c => by
    unfold allChoices at hm
    rcases List.mem_flatMap.mp hm with ⟨i0, _, hi0⟩
    by_cases heq0 : cellOf i0 = c0
    · simp only [heq0, ↓reduceIte] at hi0
      rcases List.mem_map.mp hi0 with ⟨⟨ch', wt'⟩, hmem', heqp⟩
      cases heqp
      have ih := mem_allChoices_cellCounts cellOf rem cs ch' wt' hmem' c
      have h1 : finSumNat (fun i => if cellOf i = c then countEqL i (i0 :: ch') else 0) =
          (if cellOf i0 = c then 1 else 0) +
          finSumNat (fun i => if cellOf i = c then countEqL i ch' else 0) := by
        have hsum_i0 : finSumNat (fun i : Fin N => if cellOf i = c then (if i0 = i then 1 else 0) else 0) =
                       if cellOf i0 = c then 1 else 0 := by
          have hc2 : finSumNat (fun i : Fin N => if cellOf i = c then (if i0 = i then 1 else 0) else 0) =
                     finSumNat (fun i : Fin N => if i0 = i then (if cellOf i = c then 1 else 0) else 0) :=
            finSumNat_congr (fun i => by by_cases h : i0 = i <;> by_cases hc : cellOf i = c <;> simp [h, hc])
          rw [hc2]
          exact finSumNat_ite_eq_left i0 (fun i => if cellOf i = c then 1 else 0)
        rw [← hsum_i0, ← finSumNat_add]
        apply finSumNat_congr; intro i
        by_cases hic : cellOf i = c
        · simp only [hic, ↓reduceIte, countEqL]
        · simp [hic]
      rw [h1, ih, heq0]
      simp only [countEqL]
    · simp [heq0] at hi0

theorem hitsBin_eq_finSum_countEqL {N : Nat} (maskOf : Fin N → Nat) (b : Nat) :
    ∀ (ch : List (Fin N)),
      hitsBin maskOf b ch = finSumNat (fun i => if bitSet (maskOf i) b then countEqL i ch else 0)
  | [] => by
    simp only [hitsBin, countEqL]
    exact ((finSumNat_eq_zero_iff _).mpr (fun i => by split <;> rfl)).symm
  | i0 :: ch => by
    rw [hitsBin, hitsBin_eq_finSum_countEqL maskOf b ch]
    have hsum_i0 : finSumNat (fun i : Fin N => if bitSet (maskOf i) b then (if i0 = i then 1 else 0) else 0) =
                   if bitSet (maskOf i0) b then 1 else 0 := by
      have hc2 : finSumNat (fun i : Fin N => if bitSet (maskOf i) b then (if i0 = i then 1 else 0) else 0) =
                 finSumNat (fun i : Fin N => if i0 = i then (if bitSet (maskOf i) b then 1 else 0) else 0) :=
        finSumNat_congr (fun i => by by_cases h : i0 = i <;> cases bitSet (maskOf i) b <;> simp [h])
      rw [hc2]
      exact finSumNat_ite_eq_left i0 (fun i => if bitSet (maskOf i) b then 1 else 0)
    rw [← hsum_i0, ← finSumNat_add]
    apply finSumNat_congr; intro i
    cases bitSet (maskOf i) b <;> simp [countEqL]

theorem prodDen_append : ∀ (xs ys : List (Nat × Nat)), prodDen (xs ++ ys) = prodDen xs * prodDen ys
  | [], _ => by simp [prodDen]
  | (_, d) :: xs, ys => by simp [prodDen, prodDen_append xs ys, Nat.mul_assoc]

theorem meanNum_append : ∀ (xs ys : List (Nat × Nat)),
    meanNum (xs ++ ys) = meanNum xs * prodDen ys + prodDen xs * meanNum ys
  | [], ys => by simp [meanNum, prodDen]
  | (num, den) :: xs, ys => by
    simp only [List.cons_append, meanNum, prodDen, meanNum_append xs ys, prodDen_append xs ys]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc num, Nat.mul_assoc den, Nat.mul_assoc den]
    omega

theorem meanNum_replicate (q num den : Nat) :
    meanNum (List.replicate q (num, den)) * den = q * num * prodDen (List.replicate q (num, den)) := by
  induction q with
  | zero => simp [List.replicate, meanNum, prodDen]
  | succ q ih =>
    simp only [List.replicate, meanNum, prodDen]
    rw [Nat.add_mul, Nat.mul_assoc num, Nat.mul_comm (prodDen (List.replicate q (num, den))) den,
        Nat.mul_assoc den (meanNum _) den, ih]
    -- num * (den * P) + den * (q * num * P) = (q + 1) * num * (den * P)
    have h1 : den * (q * num * prodDen (List.replicate q (num, den))) =
              q * num * (den * prodDen (List.replicate q (num, den))) := by
      rw [← Nat.mul_assoc, Nat.mul_comm den (q * num), Nat.mul_assoc]
    have h2 : num * (den * prodDen (List.replicate q (num, den))) =
              1 * num * (den * prodDen (List.replicate q (num, den))) := by simp
    rw [h1, h2, ← Nat.add_mul, ← Nat.add_mul, Nat.add_comm 1 q]

def badAnyB {N : Nat} (maskOf : Fin N → Nat) (tbin : Nat → Nat) : Nat → List (Fin N) → Bool
  | 0, _ => false
  | k + 1, ch => decide (tbin k ≤ hitsBin maskOf k ch) || badAnyB maskOf tbin k ch

/-- **Unified Section-3 Rounding Theorem (`exists_int_rounding`):**
For ANY `1 ≤ B ≤ 7`, ANY integer target `T`, ANY cell sizes `cellSizes : Fin 6 → Nat`, and ANY
scaled non-negative rational allocation `(D, W)` (`0 < D`) with exact cell sums `D * cellSizes c`
and all `B` bin loads `< D * (T + 1)`, there exists an exact integer allocation `S : Fin N → Nat`
with identical cell sums `cellSizes c` and every bin load `≤ T + 2`! -/
theorem exists_int_rounding {N B T : Nat} (hB1 : 1 ≤ B) (hB7 : B ≤ 7)
    (cellOf : Fin N → Fin 6) (maskOf : Fin N → Nat) (cellSizes : Fin 6 → Nat)
    (D : Nat) (W : Fin N → Nat) (hD : 0 < D)
    (hCells : ∀ c : Fin 6, finSumNat (fun i => if cellOf i = c then W i else 0) = D * cellSizes c)
    (hBins : ∀ b : Nat, b < B → finSumNat (fun i => if bitSet (maskOf i) b then W i else 0) < D * (T + 1)) :
    ∃ S : Fin N → Nat,
      (∀ c : Fin 6, finSumNat (fun i => if cellOf i = c then S i else 0) = cellSizes c) ∧
      (∀ b : Nat, b < B → finSumNat (fun i => if bitSet (maskOf i) b then S i else 0) ≤ T + 2) := by
  -- Step 1: Support reduction to total residual ≤ B - 1 ≤ 6!
  rcases support_reduce hB1 cellOf maskOf cellSizes _ D W rfl hD hCells hBins with
    ⟨D', W', hD', hCells', hBins', hResLe⟩
  let fl : Fin N → Nat := fun i => W' i / D'
  let rem : Fin N → Nat := fun i => W' i % D'
  let q : Fin 6 → Nat := fun c => cellSizes c - finSumNat (fun i => if cellOf i = c then fl i else 0)
  let R : Fin 6 → Nat := fun c => finSumNat (fun i => if cellOf i = c then rem i else 0)
  have hfl_le : ∀ c : Fin 6, finSumNat (fun i => if cellOf i = c then fl i else 0) ≤ cellSizes c := by
    intro c
    have h1 : D' * finSumNat (fun i => if cellOf i = c then fl i else 0) ≤ D' * cellSizes c := by
      rw [← hCells' c, ← finSumNat_mul_left]
      apply finSumNat_le; intro i
      by_cases hic : cellOf i = c
      · simp only [hic, ↓reduceIte, fl]; exact Nat.mul_div_le (W' i) D'
      · simp [hic]
    exact Nat.le_of_mul_le_mul_left h1 hD'
  have hR_eq : ∀ c : Fin 6, R c = D' * q c := by
    intro c
    have hdecomp : D' * finSumNat (fun i => if cellOf i = c then fl i else 0) + R c = D' * cellSizes c := by
      rw [← hCells' c, ← finSumNat_mul_left, ← finSumNat_add]
      apply finSumNat_congr; intro i
      by_cases hic : cellOf i = c
      · simp only [hic, ↓reduceIte, fl, rem]; exact Nat.div_add_mod (W' i) D'
      · simp [hic]
    have hqsub : D' * finSumNat (fun i => if cellOf i = c then fl i else 0) + D' * q c = D' * cellSizes c := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (hfl_le c)]
    omega
  -- Build draw list `draws : List (Fin 6)` with exactly `q c` copies of each `c : Fin 6`!
  let draws : List (Fin 6) := (finList 6).flatMap (fun c => List.replicate (q c) c)
  have hdraws_len : draws.length ≤ 6 := by
    have hlen : ∀ (L : List (Fin 6)), (L.flatMap fun c => List.replicate (q c) c).length = sumNat (L.map q) := by
      intro L
      induction L with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, List.length_append, List.length_replicate, sumNat, ih]
    have hsum : sumNat ((finList 6).map q) = finSumNat q := sumNat_map_finList q
    have hdl : draws.length = finSumNat q := (hlen (finList 6)).trans hsum
    have hqle : finSumNat q ≤ B - 1 := hResLe
    omega
  have hdraws_count : ∀ c : Fin 6, countEqL c draws = q c := by
    intro c
    have hce_app : ∀ (xs ys : List (Fin 6)), countEqL c (xs ++ ys) = countEqL c xs + countEqL c ys := by
      intro xs ys; induction xs with | nil => simp [countEqL] | cons a as ih => simp [countEqL, ih]; omega
    have hce_rep : ∀ (k : Nat) (x : Fin 6), countEqL c (List.replicate k x) = if x = c then k else 0 := by
      intro k x; induction k with
      | zero => simp [List.replicate, countEqL]
      | succ k ih => simp [List.replicate, countEqL, ih]; split <;> omega
    have haux : ∀ (L : List (Fin 6)),
        countEqL c (L.flatMap fun x => List.replicate (q x) x) =
        sumNat (L.map fun x => if x = c then q x else 0) := by
      intro L; induction L with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, hce_app, hce_rep, sumNat, ih]
    rw [haux]
    rw [sumNat_map_finList]
    exact finSumNat_ite_eq c q
  -- Define bad event per bin `b < B` and prove `7 * badWeight b < totalWeight`!
  let Fbin : Nat → Nat := fun b => finSumNat (fun i => if bitSet (maskOf i) b then fl i else 0)
  let tbin : Nat → Nat := fun b => T + 3 - Fbin b
  let xs := allChoices cellOf rem draws
  let totW := sumPairWts xs
  have hbad_lt : ∀ b : Nat, b < B →
      7 * sumPairWts (xs.filter fun p => decide (tbin b ≤ hitsBin maskOf b p.1)) < totW := by
    intro b hb
    have hFb_le : Fbin b ≤ T := by
      have h1 : D' * Fbin b < D' * (T + 1) := by
        have hle : D' * Fbin b ≤ finSumNat (fun i => if bitSet (maskOf i) b then W' i else 0) := by
          dsimp only [Fbin]; rw [← finSumNat_mul_left]
          apply finSumNat_le; intro i
          cases bitSet (maskOf i) b
          · simp
          · simp only [↓reduceIte, fl]; exact Nat.mul_div_le (W' i) D'
        exact Nat.lt_of_le_of_lt hle (hBins' b hb)
      have := Nat.lt_of_mul_lt_mul_left h1
      omega
    have ht3 : 3 ≤ tbin b := by dsimp only [tbin]; omega
    let ps := draws.map fun c =>
      (finSumNat (fun i => if cellOf i = c ∧ bitSet (maskOf i) b then rem i else 0), R c)
    have hps_len : ps.length ≤ 6 := by simp only [ps, List.length_map]; exact hdraws_len
    have hps_valid : ∀ p ∈ ps, 0 < p.2 ∧ p.1 ≤ p.2 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨c, hc_mem, rfl⟩
      have hqc_pos : 0 < q c := by
        rcases List.mem_flatMap.mp hc_mem with ⟨c', _, hc_rep⟩
        have heq := List.eq_of_mem_replicate hc_rep
        subst heq
        by_cases hq0 : q c = 0
        · rw [hq0] at hc_rep; cases hc_rep
        · omega
      refine ⟨by rw [hR_eq c]; exact Nat.mul_pos hD' hqc_pos, ?_⟩
      dsimp only [R]
      apply finSumNat_le; intro i
      by_cases hic : cellOf i = c
      · cases bitSet (maskOf i) b <;> simp [hic]
      · simp [hic]
    -- Exact identity: `D' * meanNum ps = (binSum rem b) * prodDen ps`!
    have hmean_eq : D' * meanNum ps =
        finSumNat (fun i => if bitSet (maskOf i) b then rem i else 0) * prodDen ps := by
      let hitC : Fin 6 → Nat := fun c => finSumNat (fun i => if cellOf i = c ∧ bitSet (maskOf i) b then rem i else 0)
      have haux : ∀ (L : List (Fin 6)),
          D' * meanNum ((L.flatMap fun c => List.replicate (q c) c).map fun c => (hitC c, R c)) =
          sumNat (L.map fun c => if q c = 0 then 0 else hitC c) *
          prodDen ((L.flatMap fun c => List.replicate (q c) c).map fun c => (hitC c, R c)) := by
        intro L
        induction L with
        | nil => simp [meanNum, prodDen, sumNat]
        | cons c cs ih =>
          simp only [List.flatMap_cons, List.map_append, meanNum_append, prodDen_append,
                     List.map_replicate, List.map_cons, sumNat]
          let P1 := prodDen (List.replicate (q c) (hitC c, R c))
          let P2 := prodDen ((cs.flatMap fun x => List.replicate (q x) x).map fun x => (hitC x, R x))
          let M1 := meanNum (List.replicate (q c) (hitC c, R c))
          let M2 := meanNum ((cs.flatMap fun x => List.replicate (q x) x).map fun x => (hitC x, R x))
          change D' * (M1 * P2 + P1 * M2) = ((if q c = 0 then 0 else hitC c) + sumNat (cs.map fun c => if q c = 0 then 0 else hitC c)) * (P1 * P2)
          rw [Nat.mul_add, ← Nat.mul_assoc D' M1 P2, Nat.mul_left_comm D' P1 M2]
          change D' * M1 * P2 + P1 * (D' * M2) = _
          rw [show D' * M2 = sumNat (cs.map fun c => if q c = 0 then 0 else hitC c) * P2 from ih]
          have hblock : D' * M1 = (if q c = 0 then 0 else hitC c) * P1 := by
            by_cases hq0 : q c = 0
            · simp [hq0, M1, meanNum]
            · simp only [hq0, ↓reduceIte]
              have hrep : M1 * (D' * q c) = q c * hitC c * P1 := by
                have h := meanNum_replicate (q c) (hitC c) (R c)
                rw [← hR_eq c]; exact h
              have h1 : q c * (D' * M1) = q c * (hitC c * P1) := by
                have e1 : M1 * (D' * q c) = q c * (D' * M1) := by
                  rw [Nat.mul_comm D' (q c), Nat.mul_comm M1, Nat.mul_assoc]
                have e2 : q c * hitC c * P1 = q c * (hitC c * P1) := Nat.mul_assoc _ _ _
                omega
              exact Nat.eq_of_mul_eq_mul_left (by omega) h1
          rw [hblock, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm P1 _ P2]
      have hfin := haux (finList 6)
      have hsum6 : sumNat ((finList 6).map fun c => if q c = 0 then 0 else hitC c) =
                   finSumNat (fun i => if bitSet (maskOf i) b then rem i else 0) := by
        rw [sumNat_map_finList]
        have hq0_hit0 : ∀ c : Fin 6, (if q c = 0 then 0 else hitC c) = hitC c := by
          intro c
          by_cases hq0 : q c = 0
          · simp only [hq0, ↓reduceIte]
            have hR0 : R c = 0 := by rw [hR_eq c, hq0]; simp
            have hle : hitC c ≤ R c := finSumNat_le (fun i => by by_cases hic : cellOf i = c <;> cases bitSet (maskOf i) b <;> simp [hic])
            omega
          · simp [hq0]
        rw [finSumNat_congr hq0_hit0]
        dsimp only [hitC]
        rw [finSumNat_swap]
        apply finSumNat_congr; intro i
        cases hbi : bitSet (maskOf i) b
        · simp only [Bool.false_eq_true, and_false, ↓reduceIte]; exact finSumNat_zero
        · simp only [and_true, ↓reduceIte]
          exact finSumNat_ite_eq_left (cellOf i) (fun _ => rem i)
      rw [← hsum6]
      exact hfin
    have hrem_lt : finSumNat (fun i => if bitSet (maskOf i) b then rem i else 0) < D' * (tbin b - 2) := by
      have hdecomp : D' * Fbin b + finSumNat (fun i => if bitSet (maskOf i) b then rem i else 0) =
                     finSumNat (fun i => if bitSet (maskOf i) b then W' i else 0) := by
        dsimp only [Fbin]; rw [← finSumNat_mul_left, ← finSumNat_add]
        apply finSumNat_congr; intro i
        cases bitSet (maskOf i) b
        · simp
        · simp only [↓reduceIte, fl, rem]; exact Nat.div_add_mod (W' i) D'
      have ht_eq : Fbin b + (tbin b - 2) = T + 1 := by dsimp only [tbin]; omega
      have hmul : D' * Fbin b + D' * (tbin b - 2) = D' * (T + 1) := by rw [← Nat.mul_add, ht_eq]
      have hb_lt := hBins' b hb
      omega
    have hpd_pos : 0 < prodDen ps := prodDen_pos ps (fun p h => (hps_valid p h).1)
    have hmean_lt : meanNum ps < (tbin b - 2) * prodDen ps := by
      have h1 : D' * meanNum ps < D' * ((tbin b - 2) * prodDen ps) := by
        rw [hmean_eq, ← Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hrem_lt hpd_pos
      exact Nat.lt_of_mul_lt_mul_left h1
    have h7 := bernTailNum_lt_seventh ht3 ps hps_len hps_valid hmean_lt
    have hfilt_eq := sumPairWts_allChoices_filter_bin cellOf maskOf rem b (tbin b) draws
    have htot_eq : totW = prodDen ps := by
      dsimp only [totW, xs]
      rw [sumPairWts_allChoices]
      have hpd_snd : ∀ (L : List (Fin 6)),
          prodDen (L.map fun c => (0, R c)) =
          prodDen (L.map fun c => (finSumNat (fun i => if cellOf i = c ∧ bitSet (maskOf i) b then rem i else 0), R c)) := by
        intro L; induction L with | nil => rfl | cons c cs ih => simp [prodDen, ih]
      exact hpd_snd draws
    rw [hfilt_eq, htot_eq]
    exact h7
  -- Union bound over `b < B` (`B ≤ 7`): total bad weight < totW!
  have hbad_union : ∀ k : Nat, k ≤ B →
      7 * sumPairWts (xs.filter fun p => badAnyB maskOf tbin k p.1) ≤ k * totW ∧
      (0 < k → 7 * sumPairWts (xs.filter fun p => badAnyB maskOf tbin k p.1) < k * totW) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : xs.filter (fun p => badAnyB maskOf tbin 0 p.1) = [] := by
        clear hbad_lt; induction xs with | nil => rfl | cons _ _ _ => simp [badAnyB]
      rw [h0]; simp [sumPairWts]
    | succ k ih =>
      intro hkB
      rcases ih (by omega) with ⟨hle_k, _⟩
      have hu : sumPairWts (xs.filter fun p => badAnyB maskOf tbin (k + 1) p.1) ≤
                sumPairWts (xs.filter fun p => decide (tbin k ≤ hitsBin maskOf k p.1)) +
                sumPairWts (xs.filter fun p => badAnyB maskOf tbin k p.1) :=
        sumPairWts_filter_union_le (fun ch => decide (tbin k ≤ hitsBin maskOf k ch)) (badAnyB maskOf tbin k) xs
      have hkb := hbad_lt k (by omega)
      have hm1 : (k + 1) * totW = k * totW + totW := by rw [Nat.add_mul, Nat.one_mul]
      refine ⟨by omega, fun _ => by omega⟩
  have htot_lt : sumPairWts (xs.filter fun p => badAnyB maskOf tbin B p.1) < totW := by
    have h7lt := (hbad_union B (Nat.le_refl B)).2 (by omega)
    have hBtot : B * totW ≤ 7 * totW := Nat.mul_le_mul_right totW hB7
    omega
  rcases exists_good_of_sumPairWts_lt (badAnyB maskOf tbin B) xs htot_lt with ⟨⟨ch, wt⟩, hmem, hgood, _⟩
  have hgood_all : ∀ b : Nat, b < B → hitsBin maskOf b ch < tbin b := by
    have haux : ∀ k : Nat, badAnyB maskOf tbin k ch = false → ∀ b : Nat, b < k → hitsBin maskOf b ch < tbin b := by
      intro k
      induction k with
      | zero => intro _ _ hb; omega
      | succ k ih =>
        intro hf b hb
        simp only [badAnyB, Bool.or_eq_false_iff] at hf
        by_cases hbk : b = k
        · subst hbk
          have hnd : ¬ (tbin b ≤ hitsBin maskOf b ch) := of_decide_eq_false hf.1
          omega
        · exact ih hf.2 b (by omega)
    exact haux B hgood
  -- Construct exact integer piece sizes `S i = fl i + countEqL i ch`!
  refine ⟨fun i => fl i + countEqL i ch, ?_, ?_⟩
  · intro c
    have h1 : finSumNat (fun i => if cellOf i = c then fl i + countEqL i ch else 0) =
              finSumNat (fun i => if cellOf i = c then fl i else 0) +
              finSumNat (fun i => if cellOf i = c then countEqL i ch else 0) := by
      rw [← finSumNat_add]
      apply finSumNat_congr; intro i; split <;> simp
    rw [h1, mem_allChoices_cellCounts cellOf rem draws ch wt hmem c, hdraws_count c]
    have hle := hfl_le c
    dsimp only [q]; omega
  · intro b hb
    have h1 : finSumNat (fun i => if bitSet (maskOf i) b then fl i + countEqL i ch else 0) =
              Fbin b + hitsBin maskOf b ch := by
      rw [hitsBin_eq_finSum_countEqL]
      dsimp only [Fbin]
      rw [← finSumNat_add]
      apply finSumNat_congr; intro i; cases bitSet (maskOf i) b <;> simp
    rw [h1]
    have hlt := hgood_all b hb
    dsimp only [tbin] at hlt
    omega




/-! ## Section 6: Generic Integer-Cleared Tetrahedron Certificate Checker & Soundness -/

structure TetraCert where
  B     : Nat
  an    : Nat
  ad    : Nat
  kv    : Nat
  Mv    : Nat
  Dtet  : Nat
  V0    : Nat × Nat × Nat × Nat
  V1    : Nat × Nat × Nat × Nat
  V2    : Nat × Nat × Nat × Nat
  V3    : Nat × Nat × Nat × Nat
  B0    : Int × Int × Int × Int
  B1    : Int × Int × Int × Int
  B2    : Int × Int × Int × Int
  B3    : Int × Int × Int × Int
  mP0   : List Nat
  mP1   : List Nat
  mP2   : List Nat
  mQ0   : List Nat
  mQ1   : List Nat
  mQ2   : List Nat
  W0    : List Nat
  W1    : List Nat
  W2    : List Nat
  W3    : List Nat

def evalBary (c : Int × Int × Int × Int) (x y z k : Nat) : Int :=
  c.1 * (x : Int) + c.2.1 * (y : Int) + c.2.2.1 * (z : Int) + c.2.2.2 * (k : Int)

def inTetra (cert : TetraCert) (x y z k : Nat) : Prop :=
  0 ≤ evalBary cert.B0 x y z k ∧
  0 ≤ evalBary cert.B1 x y z k ∧
  0 ≤ evalBary cert.B2 x y z k ∧
  0 ≤ evalBary cert.B3 x y z k

def allMasksOf (cert : TetraCert) : List Nat :=
  cert.mP0 ++ cert.mP1 ++ cert.mP2 ++ cert.mQ0 ++ cert.mQ1 ++ cert.mQ2

def allCellsOf (cert : TetraCert) : List (Fin 6) :=
  List.replicate cert.mP0.length ⟨0, by omega⟩ ++
  List.replicate cert.mP1.length ⟨1, by omega⟩ ++
  List.replicate cert.mP2.length ⟨2, by omega⟩ ++
  List.replicate cert.mQ0.length ⟨3, by omega⟩ ++
  List.replicate cert.mQ1.length ⟨4, by omega⟩ ++
  List.replicate cert.mQ2.length ⟨5, by omega⟩

theorem length_allCellsOf (cert : TetraCert) :
    (allCellsOf cert).length = (allMasksOf cert).length := by
  simp [allCellsOf, allMasksOf]

def checkBinLoads (B an ad kv Mv : Nat) (ms ws : List Nat) : Bool :=
  (List.range B).all fun b => decide (ad * binLoad b (ws.zip ms) ≤ an * Mv * kv)

def checkVertex (B an ad kv Mv : Nat) (mP0 mP1 mP2 mQ0 mQ1 mQ2 : List Nat)
    (V : Nat × Nat × Nat × Nat) (W : List Nat) : Bool :=
  let xv := V.1; let yv := V.2.1; let zv := V.2.2.1; let kv' := V.2.2.2
  let n0 := mP0.length; let n1 := mP1.length; let n2 := mP2.length
  let n3 := mQ0.length; let n4 := mQ1.length; let n5 := mQ2.length
  let c0 := W.take n0
  let r1 := W.drop n0; let c1 := r1.take n1
  let r2 := r1.drop n1; let c2 := r2.take n2
  let r3 := r2.drop n2; let c3 := r3.take n3
  let r4 := r3.drop n3; let c4 := r4.take n4
  let c5 := r4.drop n4
  let allMs := mP0 ++ mP1 ++ mP2 ++ mQ0 ++ mQ1 ++ mQ2
  decide (kv' = kv) &&
  decide (yv + zv ≤ kv) && decide (xv + zv ≤ kv) && decide (xv + yv ≤ kv) &&
  decide (W.length = n0 + n1 + n2 + n3 + n4 + n5) &&
  decide (sumNat c0 = Mv * xv) &&
  decide (sumNat c1 = Mv * yv) &&
  decide (sumNat c2 = Mv * zv) &&
  decide (sumNat c3 = Mv * (kv - yv - zv)) &&
  decide (sumNat c4 = Mv * (kv - xv - zv)) &&
  decide (sumNat c5 = Mv * (kv - xv - yv)) &&
  checkBinLoads B an ad kv Mv allMs W

def checkBaryInv (Dtet : Nat)
    (V0 V1 V2 V3 : Nat × Nat × Nat × Nat)
    (B0 B1 B2 B3 : Int × Int × Int × Int) : Bool :=
  let d : Int := Dtet
  let dot4 (a0 a1 a2 a3 : Int) (f : Nat × Nat × Nat × Nat → Nat) : Int :=
    a0 * (f V0 : Int) + a1 * (f V1 : Int) + a2 * (f V2 : Int) + a3 * (f V3 : Int)
  decide (dot4 B0.1 B1.1 B2.1 B3.1 Prod.fst = d) &&
  decide (dot4 B0.2.1 B1.2.1 B2.2.1 B3.2.1 Prod.fst = 0) &&
  decide (dot4 B0.2.2.1 B1.2.2.1 B2.2.2.1 B3.2.2.1 Prod.fst = 0) &&
  decide (dot4 B0.2.2.2 B1.2.2.2 B2.2.2.2 B3.2.2.2 Prod.fst = 0) &&
  decide (dot4 B0.1 B1.1 B2.1 B3.1 (fun v => v.2.1) = 0) &&
  decide (dot4 B0.2.1 B1.2.1 B2.2.1 B3.2.1 (fun v => v.2.1) = d) &&
  decide (dot4 B0.2.2.1 B1.2.2.1 B2.2.2.1 B3.2.2.1 (fun v => v.2.1) = 0) &&
  decide (dot4 B0.2.2.2 B1.2.2.2 B2.2.2.2 B3.2.2.2 (fun v => v.2.1) = 0) &&
  decide (dot4 B0.1 B1.1 B2.1 B3.1 (fun v => v.2.2.1) = 0) &&
  decide (dot4 B0.2.1 B1.2.1 B2.2.1 B3.2.1 (fun v => v.2.2.1) = 0) &&
  decide (dot4 B0.2.2.1 B1.2.2.1 B2.2.2.1 B3.2.2.1 (fun v => v.2.2.1) = d) &&
  decide (dot4 B0.2.2.2 B1.2.2.2 B2.2.2.2 B3.2.2.2 (fun v => v.2.2.1) = 0) &&
  decide (dot4 B0.1 B1.1 B2.1 B3.1 (fun v => v.2.2.2) = 0) &&
  decide (dot4 B0.2.1 B1.2.1 B2.2.1 B3.2.1 (fun v => v.2.2.2) = 0) &&
  decide (dot4 B0.2.2.1 B1.2.2.1 B2.2.2.1 B3.2.2.1 (fun v => v.2.2.2) = 0) &&
  decide (dot4 B0.2.2.2 B1.2.2.2 B2.2.2.2 B3.2.2.2 (fun v => v.2.2.2) = d)

def checkTetra (cert : TetraCert) : Bool :=
  decide (1 ≤ cert.B) && decide (cert.B ≤ 7) &&
  decide (0 < cert.ad) && decide (0 < cert.kv) &&
  decide (0 < cert.Mv) && decide (0 < cert.Dtet) &&
  allPairsCoverB cert.B cert.mP0 cert.mP1 &&
  allPairsCoverB cert.B cert.mP0 cert.mP2 &&
  allPairsCoverB cert.B cert.mP1 cert.mP2 &&
  allPairsCoverB cert.B cert.mP0 cert.mQ0 &&
  allPairsCoverB cert.B cert.mP1 cert.mQ1 &&
  allPairsCoverB cert.B cert.mP2 cert.mQ2 &&
  checkBaryInv cert.Dtet cert.V0 cert.V1 cert.V2 cert.V3 cert.B0 cert.B1 cert.B2 cert.B3 &&
  checkVertex cert.B cert.an cert.ad cert.kv cert.Mv cert.mP0 cert.mP1 cert.mP2 cert.mQ0 cert.mQ1 cert.mQ2 cert.V0 cert.W0 &&
  checkVertex cert.B cert.an cert.ad cert.kv cert.Mv cert.mP0 cert.mP1 cert.mP2 cert.mQ0 cert.mQ1 cert.mQ2 cert.V1 cert.W1 &&
  checkVertex cert.B cert.an cert.ad cert.kv cert.Mv cert.mP0 cert.mP1 cert.mP2 cert.mQ0 cert.mQ1 cert.mQ2 cert.V2 cert.W2 &&
  checkVertex cert.B cert.an cert.ad cert.kv cert.Mv cert.mP0 cert.mP1 cert.mP2 cert.mQ0 cert.mQ1 cert.mQ2 cert.V3 cert.W3

theorem bary_lin_comb {Dtet x y z k : Nat}
    {V0 V1 V2 V3 : Nat × Nat × Nat × Nat} {B0 B1 B2 B3 : Int × Int × Int × Int}
    (hinv : checkBaryInv Dtet V0 V1 V2 V3 B0 B1 B2 B3 = true)
    (l0 l1 l2 l3 : Int)
    (hl0 : l0 = evalBary B0 x y z k) (hl1 : l1 = evalBary B1 x y z k)
    (hl2 : l2 = evalBary B2 x y z k) (hl3 : l3 = evalBary B3 x y z k) :
    l0 * (V0.1 : Int) + l1 * (V1.1 : Int) + l2 * (V2.1 : Int) + l3 * (V3.1 : Int) = (Dtet : Int) * (x : Int) ∧
    l0 * (V0.2.1 : Int) + l1 * (V1.2.1 : Int) + l2 * (V2.2.1 : Int) + l3 * (V3.2.1 : Int) = (Dtet : Int) * (y : Int) ∧
    l0 * (V0.2.2.1 : Int) + l1 * (V1.2.2.1 : Int) + l2 * (V2.2.2.1 : Int) + l3 * (V3.2.2.1 : Int) = (Dtet : Int) * (z : Int) ∧
    l0 * (V0.2.2.2 : Int) + l1 * (V1.2.2.2 : Int) + l2 * (V2.2.2.2 : Int) + l3 * (V3.2.2.2 : Int) = (Dtet : Int) * (k : Int) := by
  unfold checkBaryInv at hinv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hinv
  rcases hinv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h11, h12⟩, h13⟩, h14⟩, h21⟩, h22⟩, h23⟩, h24⟩, h31⟩, h32⟩, h33⟩, h34⟩, h41⟩, h42⟩, h43⟩, h44⟩
  have hcol : ∀ (f : Nat × Nat × Nat × Nat → Nat) (r1 r2 r3 r4 : Int),
      B0.1 * (f V0 : Int) + B1.1 * (f V1 : Int) + B2.1 * (f V2 : Int) + B3.1 * (f V3 : Int) = r1 →
      B0.2.1 * (f V0 : Int) + B1.2.1 * (f V1 : Int) + B2.2.1 * (f V2 : Int) + B3.2.1 * (f V3 : Int) = r2 →
      B0.2.2.1 * (f V0 : Int) + B1.2.2.1 * (f V1 : Int) + B2.2.2.1 * (f V2 : Int) + B3.2.2.1 * (f V3 : Int) = r3 →
      B0.2.2.2 * (f V0 : Int) + B1.2.2.2 * (f V1 : Int) + B2.2.2.2 * (f V2 : Int) + B3.2.2.2 * (f V3 : Int) = r4 →
      l0 * (f V0 : Int) + l1 * (f V1 : Int) + l2 * (f V2 : Int) + l3 * (f V3 : Int) =
      r1 * (x : Int) + r2 * (y : Int) + r3 * (z : Int) + r4 * (k : Int) := by
    intro f r1 r2 r3 r4 e1 e2 e3 e4
    rw [hl0, hl1, hl2, hl3]
    unfold evalBary
    rw [← e1, ← e2, ← e3, ← e4]
    simp only [Int.add_mul]
    have c : ∀ (a b d : Int), a * b * d = a * d * b := fun a b d => Int.mul_right_comm a b d
    simp only [c _ (x : Int), c _ (y : Int), c _ (z : Int), c _ (k : Int)]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hcol Prod.fst Dtet 0 0 0 h11 h12 h13 h14; simp at this; exact this
  · have := hcol (fun v => v.2.1) 0 Dtet 0 0 h21 h22 h23 h24; simp at this; exact this
  · have := hcol (fun v => v.2.2.1) 0 0 Dtet 0 h31 h32 h33 h34; simp at this; exact this
  · have := hcol (fun v => v.2.2.2) 0 0 0 Dtet h41 h42 h43 h44; simp at this; exact this

theorem sumNat_append : ∀ (xs ys : List Nat), sumNat (xs ++ ys) = sumNat xs + sumNat ys
  | [], _ => by simp [sumNat]
  | a :: xs, ys => by simp [sumNat, sumNat_append xs ys]; omega

theorem zip_append_eq {α β : Type} : ∀ (a1 a2 : List α) (b1 b2 : List β),
    a1.length = b1.length → (a1 ++ a2).zip (b1 ++ b2) = a1.zip b1 ++ a2.zip b2
  | [], _, [], _, _ => rfl
  | _ :: _, _, [], _, h => by simp at h
  | [], _, _ :: _, _, h => by simp at h
  | a :: a1, a2, b :: b1, b2, h => by
    have h' : a1.length = b1.length := by simp at h; exact h
    simp [List.zip_cons_cons, zip_append_eq a1 a2 b1 b2 h']

theorem finSumNat_getElem_zip_cell (c : Fin 6) :
    ∀ (cs : List (Fin 6)) (ws : List Nat) (hlen : ws.length = cs.length),
      finSumNat (fun i : Fin cs.length => if cs[i] = c then ws[i.val]'(hlen.symm ▸ i.isLt) else 0) =
      sumNat ((cs.zip ws).map fun p => if p.1 = c then p.2 else 0)
  | [], [], _ => rfl
  | c0 :: cs, w0 :: ws, hlen => by
    have hlen' : ws.length = cs.length := by simp at hlen; exact hlen
    simp only [List.length_cons, finSumNat, List.zip_cons_cons, List.map_cons, sumNat]
    have ih := finSumNat_getElem_zip_cell c cs ws hlen'
    congr 1

theorem sumNat_zip_replicate (c0 c : Fin 6) :
    ∀ (ws : List Nat),
      sumNat (((List.replicate ws.length c0).zip ws).map fun p => if p.1 = c then p.2 else 0) =
      if c0 = c then sumNat ws else 0
  | [] => by simp [sumNat]
  | w :: ws => by
    simp only [List.length_cons, List.replicate, List.zip_cons_cons, List.map_cons, sumNat, sumNat_zip_replicate c0 c ws]
    by_cases heq : c0 = c <;> simp [heq]

theorem zip_append6 {α β : Type} (a0 a1 a2 a3 a4 a5 : List α) (b0 b1 b2 b3 b4 b5 : List β)
    (h0 : a0.length = b0.length) (h1 : a1.length = b1.length) (h2 : a2.length = b2.length)
    (h3 : a3.length = b3.length) (h4 : a4.length = b4.length) :
    (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5).zip (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5) =
    a0.zip b0 ++ a1.zip b1 ++ a2.zip b2 ++ a3.zip b3 ++ a4.zip b4 ++ a5.zip b5 := by
  have l4 : (a0 ++ a1 ++ a2 ++ a3 ++ a4).length = (b0 ++ b1 ++ b2 ++ b3 ++ b4).length := by simp [h0, h1, h2, h3, h4]
  have l3 : (a0 ++ a1 ++ a2 ++ a3).length = (b0 ++ b1 ++ b2 ++ b3).length := by simp [h0, h1, h2, h3]
  have l2 : (a0 ++ a1 ++ a2).length = (b0 ++ b1 ++ b2).length := by simp [h0, h1, h2]
  have l1 : (a0 ++ a1).length = (b0 ++ b1).length := by simp [h0, h1]
  rw [zip_append_eq _ _ _ _ l4, zip_append_eq _ _ _ _ l3, zip_append_eq _ _ _ _ l2,
      zip_append_eq _ _ _ _ l1, zip_append_eq _ _ _ _ h0]

theorem finSumNat_getElem_binLoad (b : Nat) :
    ∀ (ms ws : List Nat) (hlen : ws.length = ms.length),
      finSumNat (fun i : Fin ms.length => if bitSet ms[i.val] b then ws[i.val]'(hlen.symm ▸ i.isLt) else 0) =
      binLoad b (ws.zip ms)
  | [], [], _ => rfl
  | m :: ms, w :: ws, hlen => by
    have hlen' : ws.length = ms.length := by simp at hlen; exact hlen
    simp only [List.length_cons, finSumNat, List.zip_cons_cons, binLoad,
               List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_succ]
    have ih := finSumNat_getElem_binLoad b ms ws hlen'
    cases h : bitSet m b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
    · simp only [↓reduceIte]; exact congrArg (w + ·) ih

theorem cellSum_of_six_slices (c : Fin 6) (n0 n1 n2 n3 n4 n5 : Nat) (W : List Nat)
    (hlen : W.length = n0 + n1 + n2 + n3 + n4 + n5) :
    let cs : List (Fin 6) :=
      List.replicate n0 ⟨0, by omega⟩ ++ List.replicate n1 ⟨1, by omega⟩ ++
      List.replicate n2 ⟨2, by omega⟩ ++ List.replicate n3 ⟨3, by omega⟩ ++
      List.replicate n4 ⟨4, by omega⟩ ++ List.replicate n5 ⟨5, by omega⟩
    let c0 := W.take n0
    let r1 := W.drop n0; let c1 := r1.take n1
    let r2 := r1.drop n1; let c2 := r2.take n2
    let r3 := r2.drop n2; let c3 := r3.take n3
    let r4 := r3.drop n3; let c4 := r4.take n4
    let c5 := r4.drop n4
    sumNat ((cs.zip W).map fun p => if p.1 = c then p.2 else 0) =
      if c = ⟨0, by omega⟩ then sumNat c0
      else if c = ⟨1, by omega⟩ then sumNat c1
      else if c = ⟨2, by omega⟩ then sumNat c2
      else if c = ⟨3, by omega⟩ then sumNat c3
      else if c = ⟨4, by omega⟩ then sumNat c4
      else sumNat c5 := by
  dsimp only
  let c0 := W.take n0
  let r1 := W.drop n0; let c1 := r1.take n1
  let r2 := r1.drop n1; let c2 := r2.take n2
  let r3 := r2.drop n2; let c3 := r3.take n3
  let r4 := r3.drop n3; let c4 := r4.take n4
  let c5 := r4.drop n4
  have hc0l : c0.length = n0 := by dsimp only [c0]; rw [List.length_take]; omega
  have hr1l : r1.length = n1 + n2 + n3 + n4 + n5 := by dsimp only [r1]; rw [List.length_drop]; omega
  have hc1l : c1.length = n1 := by dsimp only [c1]; rw [List.length_take]; omega
  have hr2l : r2.length = n2 + n3 + n4 + n5 := by dsimp only [r2]; rw [List.length_drop]; omega
  have hc2l : c2.length = n2 := by dsimp only [c2]; rw [List.length_take]; omega
  have hr3l : r3.length = n3 + n4 + n5 := by dsimp only [r3]; rw [List.length_drop]; omega
  have hc3l : c3.length = n3 := by dsimp only [c3]; rw [List.length_take]; omega
  have hr4l : r4.length = n4 + n5 := by dsimp only [r4]; rw [List.length_drop]; omega
  have hc4l : c4.length = n4 := by dsimp only [c4]; rw [List.length_take]; omega
  have hc5l : c5.length = n5 := by dsimp only [c5]; rw [List.length_drop]; omega
  have hWsplit : W = c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 := by
    have e0 : W = c0 ++ r1 := (List.take_append_drop n0 W).symm
    have e1 : r1 = c1 ++ r2 := (List.take_append_drop n1 r1).symm
    have e2 : r2 = c2 ++ r3 := (List.take_append_drop n2 r2).symm
    have e3 : r3 = c3 ++ r4 := (List.take_append_drop n3 r3).symm
    have e4 : r4 = c4 ++ c5 := (List.take_append_drop n4 r4).symm
    rw [e0, e1, e2, e3, e4]; simp [List.append_assoc]
  conv => lhs; arg 1; arg 2; arg 2; rw [hWsplit]
  have hzip : (List.replicate n0 (⟨0, by omega⟩ : Fin 6) ++ List.replicate n1 (⟨1, by omega⟩ : Fin 6) ++
      List.replicate n2 (⟨2, by omega⟩ : Fin 6) ++ List.replicate n3 (⟨3, by omega⟩ : Fin 6) ++
      List.replicate n4 (⟨4, by omega⟩ : Fin 6) ++ List.replicate n5 (⟨5, by omega⟩ : Fin 6)).zip
      (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5) =
      (List.replicate c0.length (⟨0, by omega⟩ : Fin 6)).zip c0 ++
      (List.replicate c1.length (⟨1, by omega⟩ : Fin 6)).zip c1 ++
      (List.replicate c2.length (⟨2, by omega⟩ : Fin 6)).zip c2 ++
      (List.replicate c3.length (⟨3, by omega⟩ : Fin 6)).zip c3 ++
      (List.replicate c4.length (⟨4, by omega⟩ : Fin 6)).zip c4 ++
      (List.replicate c5.length (⟨5, by omega⟩ : Fin 6)).zip c5 := by
    rw [← hc0l, ← hc1l, ← hc2l, ← hc3l, ← hc4l, ← hc5l]
    exact zip_append6 _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp)
  rw [hzip]
  simp only [List.map_append, sumNat_append, sumNat_zip_replicate]
  rcases c with ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [c0, c1, c2, c3, c4, c5, r1, r2, r3, r4, Nat.add_assoc]

theorem length_finList : ∀ n : Nat, (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp [finList, length_finList n]

theorem getElem_map_finList {α : Type} :
    ∀ {n : Nat} (f : Fin n → α) (i : Fin n),
      ((finList n).map f)[i.val]'(by rw [List.length_map, length_finList]; exact i.isLt) = f i
  | 0, _, i => Fin.elim0 i
  | n + 1, f, ⟨0, _⟩ => rfl
  | n + 1, f, ⟨k + 1, hk⟩ => by
    simp only [finList, List.map_cons, List.getElem_cons_succ, List.map_map]
    exact getElem_map_finList (fun j : Fin n => f j.succ) ⟨k, by omega⟩

theorem finSumNat_reindex {n1 n2 : Nat} (h : n1 = n2) (f : Fin n1 → Nat) (g : Fin n2 → Nat)
    (hfg : ∀ i : Fin n1, f i = g ⟨i.val, h ▸ i.isLt⟩) : finSumNat f = finSumNat g := by
  subst h; exact finSumNat_congr hfg

/-- Standalone helper extracting vertex feasibility from `checkVertex = true`. -/
theorem checkVertex_sound (cert : TetraCert) (Vt : Nat × Nat × Nat × Nat) (Wt : List Nat)
    (hV : checkVertex cert.B cert.an cert.ad cert.kv cert.Mv
            cert.mP0 cert.mP1 cert.mP2 cert.mQ0 cert.mQ1 cert.mQ2 Vt Wt = true) :
    let ms := allMasksOf cert
    let cs := allCellsOf cert
    let hcs := length_allCellsOf cert
    Vt.2.2.2 = cert.kv ∧ Vt.2.1 + Vt.2.2.1 ≤ cert.kv ∧
    Vt.1 + Vt.2.2.1 ≤ cert.kv ∧ Vt.1 + Vt.2.1 ≤ cert.kv ∧
    ∃ hWl : Wt.length = ms.length,
      (∀ c : Fin 6, finSumNat (fun i : Fin ms.length =>
          if cs[i.val]'(hcs.symm ▸ i.isLt) = c then Wt[i.val]'(hWl.symm ▸ i.isLt) else 0) =
        cert.Mv * (if c = ⟨0, by omega⟩ then Vt.1
                   else if c = ⟨1, by omega⟩ then Vt.2.1
                   else if c = ⟨2, by omega⟩ then Vt.2.2.1
                   else if c = ⟨3, by omega⟩ then cert.kv - Vt.2.1 - Vt.2.2.1
                   else if c = ⟨4, by omega⟩ then cert.kv - Vt.1 - Vt.2.2.1
                   else cert.kv - Vt.1 - Vt.2.1)) ∧
      (∀ b : Nat, b < cert.B →
        cert.ad * finSumNat (fun i : Fin ms.length =>
          if bitSet ms[i.val] b then Wt[i.val]'(hWl.symm ▸ i.isLt) else 0) ≤
        cert.an * cert.Mv * cert.kv) := by
  dsimp only
  unfold checkVertex checkBinLoads at hV
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hV
  rcases hV with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvk, hyzv⟩, hxzv⟩, hxyv⟩, hWl0⟩, hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hbl⟩
  have hms_len : (allMasksOf cert).length =
      cert.mP0.length + cert.mP1.length + cert.mP2.length + cert.mQ0.length + cert.mQ1.length + cert.mQ2.length := by
    simp [allMasksOf]; omega
  have hWl : Wt.length = (allMasksOf cert).length := hWl0.trans hms_len.symm
  refine ⟨hvk, hyzv, hxzv, hxyv, hWl, ?_, ?_⟩
  · intro c
    have hcs := length_allCellsOf cert
    have h1 := finSumNat_getElem_zip_cell c (allCellsOf cert) Wt (hWl.trans hcs.symm)
    have h2 := cellSum_of_six_slices c cert.mP0.length cert.mP1.length cert.mP2.length
                 cert.mQ0.length cert.mQ1.length cert.mQ2.length Wt hWl0
    have hre : finSumNat (fun i : Fin (allMasksOf cert).length =>
                 if (allCellsOf cert)[i.val]'(hcs.symm ▸ i.isLt) = c then Wt[i.val]'(hWl.symm ▸ i.isLt) else 0) =
               finSumNat (fun i : Fin (allCellsOf cert).length =>
                 if (allCellsOf cert)[i] = c then Wt[i.val]'((hWl.trans hcs.symm).symm ▸ i.isLt) else 0) :=
      finSumNat_reindex hcs.symm _ _ (fun _ => rfl)
    rw [hre, h1]
    dsimp only [allCellsOf]
    rw [h2]
    rcases c with ⟨v, hv⟩
    have hc6 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
    rcases hc6 with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [Fin.ext_iff, ↓reduceIte] using hs0
    · simpa only [Fin.ext_iff, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hs1
    · simpa only [Fin.ext_iff, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] using hs2
    · simpa only [Fin.ext_iff, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte] using hs3
    · simpa only [Fin.ext_iff, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte] using hs4
    · simpa only [Fin.ext_iff, show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte] using hs5
  · intro b hb
    have hmem : b ∈ List.range cert.B := List.mem_range.mpr hb
    have hb_ok := of_decide_eq_true (List.all_eq_true.mp hbl b hmem)
    rw [finSumNat_getElem_binLoad b (allMasksOf cert) Wt hWl]
    exact hb_ok

/-- Standalone helper: barycentric interpolation + Section-3 rounding inside one `TetraCert`. -/
theorem tetra_exists_int_slices (cert : TetraCert) (hchk : checkTetra cert = true)
    (x y z k : Nat) (hyz : y + z ≤ k) (hxz : x + z ≤ k) (hxy : x + y ≤ k)
    (hin : inTetra cert x y z k) :
    ∃ (sP0 sP1 sP2 sQ0 sQ1 sQ2 : List Nat),
      sP0.length = cert.mP0.length ∧ sP1.length = cert.mP1.length ∧
      sP2.length = cert.mP2.length ∧ sQ0.length = cert.mQ0.length ∧
      sQ1.length = cert.mQ1.length ∧ sQ2.length = cert.mQ2.length ∧
      sumNat sP0 = x ∧ sumNat sP1 = y ∧ sumNat sP2 = z ∧
      sumNat sQ0 = k - y - z ∧ sumNat sQ1 = k - x - z ∧ sumNat sQ2 = k - x - y ∧
      ∀ j, j < cert.B →
        binLoad j (sP0.zip cert.mP0 ++ sP1.zip cert.mP1 ++ sP2.zip cert.mP2 ++
                   sQ0.zip cert.mQ0 ++ sQ1.zip cert.mQ1 ++ sQ2.zip cert.mQ2) ≤
        cert.an * k / cert.ad + 2 := by
  unfold checkTetra at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB1, hB7⟩, had⟩, _hkv⟩, hMv⟩, hDtet⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hinv⟩, hv0⟩, hv1⟩, hv2⟩, hv3⟩
  rcases hin with ⟨hl0_nn, hl1_nn, hl2_nn, hl3_nn⟩
  let l0 := (evalBary cert.B0 x y z k).toNat
  let l1 := (evalBary cert.B1 x y z k).toNat
  let l2 := (evalBary cert.B2 x y z k).toNat
  let l3 := (evalBary cert.B3 x y z k).toNat
  have hbary := bary_lin_comb hinv l0 l1 l2 l3
    (Int.toNat_of_nonneg hl0_nn) (Int.toNat_of_nonneg hl1_nn)
    (Int.toNat_of_nonneg hl2_nn) (Int.toNat_of_nonneg hl3_nn)
  have hbx : l0 * cert.V0.1 + l1 * cert.V1.1 + l2 * cert.V2.1 + l3 * cert.V3.1 = cert.Dtet * x := by have := hbary.1; omega
  have hby : l0 * cert.V0.2.1 + l1 * cert.V1.2.1 + l2 * cert.V2.2.1 + l3 * cert.V3.2.1 = cert.Dtet * y := by have := hbary.2.1; omega
  have hbz : l0 * cert.V0.2.2.1 + l1 * cert.V1.2.2.1 + l2 * cert.V2.2.2.1 + l3 * cert.V3.2.2.1 = cert.Dtet * z := by have := hbary.2.2.1; omega
  have hbk : l0 * cert.V0.2.2.2 + l1 * cert.V1.2.2.2 + l2 * cert.V2.2.2.2 + l3 * cert.V3.2.2.2 = cert.Dtet * k := by have := hbary.2.2.2; omega
  rcases checkVertex_sound cert cert.V0 cert.W0 hv0 with ⟨hvk0, hyz0, hxz0, hxy0, hW0l, hW0c, hW0b⟩
  rcases checkVertex_sound cert cert.V1 cert.W1 hv1 with ⟨hvk1, hyz1, hxz1, hxy1, hW1l, hW1c, hW1b⟩
  rcases checkVertex_sound cert cert.V2 cert.W2 hv2 with ⟨hvk2, hyz2, hxz2, hxy2, hW2l, hW2c, hW2b⟩
  rcases checkVertex_sound cert cert.V3 cert.W3 hv3 with ⟨hvk3, hyz3, hxz3, hxy3, hW3l, hW3c, hW3b⟩
  have hsum_k : l0 * cert.kv + l1 * cert.kv + l2 * cert.kv + l3 * cert.kv = cert.Dtet * k := by
    rw [hvk0, hvk1, hvk2, hvk3] at hbk; exact hbk
  let ms := allMasksOf cert
  let cs := allCellsOf cert
  have hcs := length_allCellsOf cert
  let N := ms.length
  let cellOf : Fin N → Fin 6 := fun i => cs[i.val]'(hcs.symm ▸ i.isLt)
  let maskOf : Fin N → Nat := fun i => ms[i.val]
  let D := cert.Mv * cert.Dtet
  have hD : 0 < D := Nat.mul_pos hMv hDtet
  let Wcomb : Fin N → Nat := fun i =>
    l0 * cert.W0[i.val]'(hW0l.symm ▸ i.isLt) + l1 * cert.W1[i.val]'(hW1l.symm ▸ i.isLt) +
    l2 * cert.W2[i.val]'(hW2l.symm ▸ i.isLt) + l3 * cert.W3[i.val]'(hW3l.symm ▸ i.isLt)
  let cellSizes : Fin 6 → Nat := fun c =>
    if c = ⟨0, by omega⟩ then x
    else if c = ⟨1, by omega⟩ then y
    else if c = ⟨2, by omega⟩ then z
    else if c = ⟨3, by omega⟩ then k - y - z
    else if c = ⟨4, by omega⟩ then k - x - z
    else k - x - y
  have hsub4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 s1 s2 : Nat,
      a0 + b0 ≤ cert.kv → a1 + b1 ≤ cert.kv → a2 + b2 ≤ cert.kv → a3 + b3 ≤ cert.kv →
      s1 + s2 ≤ k →
      l0 * a0 + l1 * a1 + l2 * a2 + l3 * a3 = cert.Dtet * s1 →
      l0 * b0 + l1 * b1 + l2 * b2 + l3 * b3 = cert.Dtet * s2 →
      l0 * (cert.kv - a0 - b0) + l1 * (cert.kv - a1 - b1) +
      l2 * (cert.kv - a2 - b2) + l3 * (cert.kv - a3 - b3) = cert.Dtet * (k - s1 - s2) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 s1 s2 h0 h1 h2 h3 hs ha hb
    have h1x : ∀ l a b kv0 : Nat, a + b ≤ kv0 → l * (kv0 - a - b) + l * a + l * b = l * kv0 := by
      intro l a b kv0 h; rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
    have e0 := h1x l0 a0 b0 cert.kv h0
    have e1 := h1x l1 a1 b1 cert.kv h1
    have e2 := h1x l2 a2 b2 cert.kv h2
    have e3 := h1x l3 a3 b3 cert.kv h3
    have ek := h1x cert.Dtet s1 s2 k hs
    omega
  have hfac : ∀ a0 a1 a2 a3 s : Nat,
      l0 * a0 + l1 * a1 + l2 * a2 + l3 * a3 = cert.Dtet * s →
      l0 * (cert.Mv * a0) + l1 * (cert.Mv * a1) + l2 * (cert.Mv * a2) + l3 * (cert.Mv * a3) = D * s := by
    intro a0 a1 a2 a3 s heq
    calc l0 * (cert.Mv * a0) + l1 * (cert.Mv * a1) + l2 * (cert.Mv * a2) + l3 * (cert.Mv * a3)
        = cert.Mv * (l0 * a0 + l1 * a1 + l2 * a2 + l3 * a3) := by
          simp only [Nat.mul_add, Nat.mul_left_comm _ cert.Mv]
      _ = cert.Mv * (cert.Dtet * s) := by rw [heq]
      _ = D * s := (Nat.mul_assoc cert.Mv cert.Dtet s).symm
  have hCellsComb : ∀ c : Fin 6, finSumNat (fun i => if cellOf i = c then Wcomb i else 0) = D * cellSizes c := by
    intro c
    have hsplit : finSumNat (fun i => if cellOf i = c then Wcomb i else 0) =
        l0 * finSumNat (fun i => if cellOf i = c then cert.W0[i.val]'(hW0l.symm ▸ i.isLt) else 0) +
        l1 * finSumNat (fun i => if cellOf i = c then cert.W1[i.val]'(hW1l.symm ▸ i.isLt) else 0) +
        l2 * finSumNat (fun i => if cellOf i = c then cert.W2[i.val]'(hW2l.symm ▸ i.isLt) else 0) +
        l3 * finSumNat (fun i => if cellOf i = c then cert.W3[i.val]'(hW3l.symm ▸ i.isLt) else 0) := by
      simp only [← finSumNat_mul_left, ← finSumNat_add]
      apply finSumNat_congr; intro i
      by_cases hic : cellOf i = c <;> simp [hic, Wcomb]
    rw [hsplit, hW0c c, hW1c c, hW2c c, hW3c c]
    rcases c with ⟨v, hv⟩
    have hc6 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
    rcases hc6 with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [cellSizes, ↓reduceIte]; exact hfac _ _ _ _ _ hbx
    · simp only [cellSizes, Fin.mk.injEq, Nat.one_ne_zero, ↓reduceIte]; exact hfac _ _ _ _ _ hby
    · simp only [cellSizes, Fin.mk.injEq, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ↓reduceIte]
      exact hfac _ _ _ _ _ hbz
    · simp only [cellSizes, Fin.mk.injEq, show (3 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega, ↓reduceIte]
      exact hfac _ _ _ _ _ (hsub4 _ _ _ _ _ _ _ _ _ _ hyz0 hyz1 hyz2 hyz3 hyz hby hbz)
    · simp only [cellSizes, Fin.mk.injEq, show (4 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega, ↓reduceIte]
      exact hfac _ _ _ _ _ (hsub4 _ _ _ _ _ _ _ _ _ _ hxz0 hxz1 hxz2 hxz3 hxz hbx hbz)
    · simp only [cellSizes, Fin.mk.injEq, show (5 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 4 by omega, ↓reduceIte]
      exact hfac _ _ _ _ _ (hsub4 _ _ _ _ _ _ _ _ _ _ hxy0 hxy1 hxy2 hxy3 hxy hbx hby)
  let T := cert.an * k / cert.ad
  have hBinsComb : ∀ b : Nat, b < cert.B →
      finSumNat (fun i => if bitSet (maskOf i) b then Wcomb i else 0) < D * (T + 1) := by
    intro b hb
    have hsplit : finSumNat (fun i => if bitSet (maskOf i) b then Wcomb i else 0) =
        l0 * finSumNat (fun i => if bitSet (maskOf i) b then cert.W0[i.val]'(hW0l.symm ▸ i.isLt) else 0) +
        l1 * finSumNat (fun i => if bitSet (maskOf i) b then cert.W1[i.val]'(hW1l.symm ▸ i.isLt) else 0) +
        l2 * finSumNat (fun i => if bitSet (maskOf i) b then cert.W2[i.val]'(hW2l.symm ▸ i.isLt) else 0) +
        l3 * finSumNat (fun i => if bitSet (maskOf i) b then cert.W3[i.val]'(hW3l.symm ▸ i.isLt) else 0) := by
      simp only [← finSumNat_mul_left, ← finSumNat_add]
      apply finSumNat_congr; intro i
      cases bitSet (maskOf i) b <;> simp [Wcomb]
    have hle_ad : cert.ad * finSumNat (fun i => if bitSet (maskOf i) b then Wcomb i else 0) ≤ cert.an * D * k := by
      rw [hsplit]
      have m0 := Nat.mul_le_mul_left l0 (hW0b b hb)
      have m1 := Nat.mul_le_mul_left l1 (hW1b b hb)
      have m2 := Nat.mul_le_mul_left l2 (hW2b b hb)
      have m3 := Nat.mul_le_mul_left l3 (hW3b b hb)
      have hrhs : l0 * (cert.an * cert.Mv * cert.kv) + l1 * (cert.an * cert.Mv * cert.kv) +
                  l2 * (cert.an * cert.Mv * cert.kv) + l3 * (cert.an * cert.Mv * cert.kv) = cert.an * D * k := by
        calc l0 * (cert.an * cert.Mv * cert.kv) + l1 * (cert.an * cert.Mv * cert.kv) +
             l2 * (cert.an * cert.Mv * cert.kv) + l3 * (cert.an * cert.Mv * cert.kv)
            = cert.an * cert.Mv * (l0 * cert.kv + l1 * cert.kv + l2 * cert.kv + l3 * cert.kv) := by
              simp only [Nat.mul_add, Nat.mul_left_comm _ (cert.an * cert.Mv)]
          _ = cert.an * cert.Mv * (cert.Dtet * k) := by rw [hsum_k]
          _ = cert.an * D * k := by dsimp only [D]; simp only [Nat.mul_assoc]
      have hlhs : cert.ad * (l0 * finSumNat (fun i => if bitSet (maskOf i) b then cert.W0[i.val]'(hW0l.symm ▸ i.isLt) else 0) +
          l1 * finSumNat (fun i => if bitSet (maskOf i) b then cert.W1[i.val]'(hW1l.symm ▸ i.isLt) else 0) +
          l2 * finSumNat (fun i => if bitSet (maskOf i) b then cert.W2[i.val]'(hW2l.symm ▸ i.isLt) else 0) +
          l3 * finSumNat (fun i => if bitSet (maskOf i) b then cert.W3[i.val]'(hW3l.symm ▸ i.isLt) else 0)) =
          l0 * (cert.ad * finSumNat (fun i => if bitSet (maskOf i) b then cert.W0[i.val]'(hW0l.symm ▸ i.isLt) else 0)) +
          l1 * (cert.ad * finSumNat (fun i => if bitSet (maskOf i) b then cert.W1[i.val]'(hW1l.symm ▸ i.isLt) else 0)) +
          l2 * (cert.ad * finSumNat (fun i => if bitSet (maskOf i) b then cert.W2[i.val]'(hW2l.symm ▸ i.isLt) else 0)) +
          l3 * (cert.ad * finSumNat (fun i => if bitSet (maskOf i) b then cert.W3[i.val]'(hW3l.symm ▸ i.isLt) else 0)) := by
        simp only [Nat.mul_add, Nat.mul_left_comm cert.ad]
      rw [hlhs, ← hrhs]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m0 m1) m2) m3
    have hdiv : cert.an * k < cert.ad * (T + 1) := by
      have h := div_lt_succ_mul (a := cert.an * k) had
      rw [Nat.mul_comm (cert.an * k / cert.ad + 1) cert.ad] at h; exact h
    have hlt_ad : cert.ad * finSumNat (fun i => if bitSet (maskOf i) b then Wcomb i else 0) < cert.ad * (D * (T + 1)) := by
      have h1 : cert.an * D * k = D * (cert.an * k) := by rw [Nat.mul_comm cert.an D, Nat.mul_assoc]
      have h2 : D * (cert.an * k) < D * (cert.ad * (T + 1)) := Nat.mul_lt_mul_of_pos_left hdiv hD
      have h3 : D * (cert.ad * (T + 1)) = cert.ad * (D * (T + 1)) := Nat.mul_left_comm D cert.ad (T + 1)
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt_ad
  rcases exists_int_rounding hB1 hB7 cellOf maskOf cellSizes D Wcomb hD hCellsComb hBinsComb with
    ⟨S, hScells, hSbins⟩
  let sList : List Nat := (finList N).map S
  have hsLen : sList.length = N := by simp [sList, length_finList]
  have hsGet : ∀ i : Fin N, sList[i.val]'(hsLen.symm ▸ i.isLt) = S i := fun i => getElem_map_finList S i
  let n0 := cert.mP0.length; let n1 := cert.mP1.length; let n2 := cert.mP2.length
  let n3 := cert.mQ0.length; let n4 := cert.mQ1.length; let n5 := cert.mQ2.length
  have hN_eq : N = n0 + n1 + n2 + n3 + n4 + n5 := by simp [N, ms, allMasksOf, n0, n1, n2, n3, n4, n5]; omega
  let sP0 := sList.take n0
  let r1 := sList.drop n0; let sP1 := r1.take n1
  let r2 := r1.drop n1; let sP2 := r2.take n2
  let r3 := r2.drop n2; let sQ0 := r3.take n3
  let r4 := r3.drop n3; let sQ1 := r4.take n4
  let sQ2 := r4.drop n4
  have hlP0 : sP0.length = n0 := by dsimp only [sP0]; rw [List.length_take]; omega
  have hr1l : r1.length = n1 + n2 + n3 + n4 + n5 := by dsimp only [r1]; rw [List.length_drop]; omega
  have hlP1 : sP1.length = n1 := by dsimp only [sP1]; rw [List.length_take]; omega
  have hr2l : r2.length = n2 + n3 + n4 + n5 := by dsimp only [r2]; rw [List.length_drop]; omega
  have hlP2 : sP2.length = n2 := by dsimp only [sP2]; rw [List.length_take]; omega
  have hr3l : r3.length = n3 + n4 + n5 := by dsimp only [r3]; rw [List.length_drop]; omega
  have hlQ0 : sQ0.length = n3 := by dsimp only [sQ0]; rw [List.length_take]; omega
  have hr4l : r4.length = n4 + n5 := by dsimp only [r4]; rw [List.length_drop]; omega
  have hlQ1 : sQ1.length = n4 := by dsimp only [sQ1]; rw [List.length_take]; omega
  have hlQ2 : sQ2.length = n5 := by dsimp only [sQ2]; rw [List.length_drop]; omega
  have hsCellEq : ∀ c : Fin 6,
      (if c = ⟨0, by omega⟩ then sumNat sP0
       else if c = ⟨1, by omega⟩ then sumNat sP1
       else if c = ⟨2, by omega⟩ then sumNat sP2
       else if c = ⟨3, by omega⟩ then sumNat sQ0
       else if c = ⟨4, by omega⟩ then sumNat sQ1
       else sumNat sQ2) = cellSizes c := by
    intro c
    have h1 := finSumNat_getElem_zip_cell c cs sList (hsLen.trans hcs.symm)
    have h2 := cellSum_of_six_slices c n0 n1 n2 n3 n4 n5 sList (hsLen.trans hN_eq)
    have hre : finSumNat (fun i : Fin N => if cellOf i = c then S i else 0) =
               finSumNat (fun i : Fin cs.length => if cs[i] = c then sList[i.val]'((hsLen.trans hcs.symm).symm ▸ i.isLt) else 0) :=
      finSumNat_reindex hcs.symm _ _ (fun i => by dsimp only [cellOf]; rw [← hsGet i]; rfl)
    have hsc := hScells c
    rw [hre, h1] at hsc
    dsimp only [cs, allCellsOf, n0, n1, n2, n3, n4, n5] at hsc h2
    rw [h2] at hsc
    exact hsc
  have hzip_eq : sList.zip ms =
      sP0.zip cert.mP0 ++ sP1.zip cert.mP1 ++ sP2.zip cert.mP2 ++
      sQ0.zip cert.mQ0 ++ sQ1.zip cert.mQ1 ++ sQ2.zip cert.mQ2 := by
    have hSsplit : sList = sP0 ++ sP1 ++ sP2 ++ sQ0 ++ sQ1 ++ sQ2 := by
      have e0 : sList = sP0 ++ r1 := (List.take_append_drop n0 sList).symm
      have e1 : r1 = sP1 ++ r2 := (List.take_append_drop n1 r1).symm
      have e2 : r2 = sP2 ++ r3 := (List.take_append_drop n2 r2).symm
      have e3 : r3 = sQ0 ++ r4 := (List.take_append_drop n3 r3).symm
      have e4 : r4 = sQ1 ++ sQ2 := (List.take_append_drop n4 r4).symm
      rw [e0, e1, e2, e3, e4]; simp [List.append_assoc]
    conv => lhs; arg 1; rw [hSsplit]
    exact zip_append6 sP0 sP1 sP2 sQ0 sQ1 sQ2 cert.mP0 cert.mP1 cert.mP2 cert.mQ0 cert.mQ1 cert.mQ2
      hlP0 hlP1 hlP2 hlQ0 hlQ1
  refine ⟨sP0, sP1, sP2, sQ0, sQ1, sQ2, hlP0, hlP1, hlP2, hlQ0, hlQ1, hlQ2,
    by have := hsCellEq ⟨0, by omega⟩; simpa [cellSizes] using this,
    by have := hsCellEq ⟨1, by omega⟩; simpa [cellSizes] using this,
    by have := hsCellEq ⟨2, by omega⟩; simpa [cellSizes] using this,
    by have := hsCellEq ⟨3, by omega⟩; simpa [cellSizes] using this,
    by have := hsCellEq ⟨4, by omega⟩; simpa [cellSizes] using this,
    by have := hsCellEq ⟨5, by omega⟩; simpa [cellSizes] using this, ?_⟩
  intro j hj
  rw [← hzip_eq, ← finSumNat_getElem_binLoad j ms sList hsLen]
  have hcongr : finSumNat (fun i : Fin N => if bitSet (maskOf i) j then sList[i.val]'(hsLen.symm ▸ i.isLt) else 0) =
                finSumNat (fun i : Fin N => if bitSet (maskOf i) j then S i else 0) :=
    finSumNat_congr (fun i => by rw [hsGet i])
  rw [hcongr]
  exact hSbins j hj

/-- **Generic Tetrahedron Contradiction:** concise 20-line driver combining `tetra_exists_int_slices`
with `bins_contradiction` (reused across all 19 tetrahedra of `r = 8, 9, 10`). -/
theorem tetra_contradiction {V : Type u} [DecidableEq V] {H : List V → Prop}
    {k : Nat} (cert : TetraCert) (hchk : checkTetra cert = true)
    (hU : Uniform H k) (hP : PropR H (cert.B + 3))
    (hAv : Avoidable H (cert.an * k / cert.ad + 2))
    {A1 A2 A3 : List V} (hH1 : H A1) (hH2 : H A2) (hH3 : H A3) (hgt : GoodTriple A1 A2 A3)
    (hin : inTetra cert (atomP0 A1 A2 A3).length (atomP1 A1 A2 A3).length (atomP2 A1 A2 A3).length k) :
    False := by
  have hchk' := hchk
  unfold checkTetra at hchk'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk'
  rcases hchk' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hc01⟩, hc02⟩, hc12⟩, hc03⟩, hc14⟩, hc25⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rcases hU A1 hH1 with ⟨hnd1, hlen1⟩
  rcases hU A2 hH2 with ⟨hnd2, hlen2⟩
  rcases hU A3 hH3 with ⟨hnd3, hlen3⟩
  have hA1 := atom_sum_A1 hnd1 hgt
  have hA2 := atom_sum_A2 hnd1 hnd2 hgt
  have hA3 := atom_sum_A3 hnd1 hnd2 hnd3 hgt
  rcases tetra_exists_int_slices cert hchk
      (atomP0 A1 A2 A3).length (atomP1 A1 A2 A3).length (atomP2 A1 A2 A3).length k
      (by omega) (by omega) (by omega) hin with
    ⟨sP0, sP1, sP2, sQ0, sQ1, sQ2, hlP0, hlP1, hlP2, hlQ0, hlQ1, hlQ2,
     hs0, hs1, hs2, hs3, hs4, hs5, hLoads⟩
  exact bins_contradiction hP hAv hH1 hH2 hH3 hgt
    cert.mP0 cert.mP1 cert.mP2 cert.mQ0 cert.mQ1 cert.mQ2
    sP0 sP1 sP2 sQ0 sQ1 sQ2 hlP0 hlP1 hlP2 hlQ0 hlQ1 hlQ2
    hs0 hs1 hs2 (by omega) (by omega) (by omega) hc01 hc02 hc12 hc03 hc14 hc25 hLoads

/-! ## Section 7: Verified Certificates & Main Theorems for `r = 8, 9, 10` -/

-- ### Certificates for r = 8 (`B = 5`, `a = 4/5`, `h = 9/20`, 6 tetrahedra)

def cert_r8_t0 : TetraCert := {
  B := 5, an := 4, ad := 5, kv := 20, Mv := 18, Dtet := 20,
  V0 := (0, 0, 0, 20),
  V1 := (4, 9, 9, 20),
  V2 := (4, 4, 9, 20),
  V3 := (4, 4, 4, 20),
  B0 := ((-5 : Int), 0, 0, 1),
  B1 := ((-4 : Int), 4, 0, 0),
  B2 := (0, (-4 : Int), 4, 0),
  B3 := (9, 0, (-4 : Int), 0),
  mP0 := [24, 21], mP1 := [21, 9], mP2 := [14, 26],
  mQ0 := [12, 16], mQ1 := [1, 12, 24], mQ2 := [2, 8, 20],
  W0 := [0, 0, 0, 0, 0, 0, 135, 225, 270, 90, 0, 270, 45, 45],
  W1 := [72, 0, 128, 34, 140, 22, 0, 36, 116, 0, 10, 116, 0, 10],
  W2 := [0, 72, 0, 72, 144, 18, 0, 126, 126, 0, 0, 114, 42, 60],
  W3 := [72, 0, 0, 72, 72, 0, 18, 198, 198, 18, 0, 198, 18, 0]
}
theorem cert_r8_t0_ok : checkTetra cert_r8_t0 = true := by decide

def cert_r8_t1 : TetraCert := {
  B := 5, an := 4, ad := 5, kv := 20, Mv := 70, Dtet := 180,
  V0 := (0, 0, 0, 20),
  V1 := (4, 9, 9, 20),
  V2 := (4, 4, 9, 20),
  V3 := (0, 0, 9, 20),
  B0 := (0, 0, (-20 : Int), 9),
  B1 := ((-36 : Int), 36, 0, 0),
  B2 := (81, (-36 : Int), 0, 0),
  B3 := ((-45 : Int), 0, 20, 0),
  mP0 := [17], mP1 := [28, 21], mP2 := [11, 7],
  mQ0 := [9, 16], mQ1 := [4, 16], mQ2 := [1, 2, 12],
  W0 := [0, 0, 0, 0, 0, 875, 525, 875, 525, 175, 1050, 175],
  W1 := [280, 476, 154, 616, 14, 0, 140, 448, 42, 28, 462, 0],
  W2 := [280, 280, 0, 550, 80, 0, 490, 470, 20, 160, 440, 240],
  W3 := [0, 0, 0, 550, 80, 0, 770, 470, 300, 440, 440, 520]
}
theorem cert_r8_t1_ok : checkTetra cert_r8_t1 = true := by decide

def cert_r8_t2 : TetraCert := {
  B := 5, an := 4, ad := 5, kv := 20, Mv := 35, Dtet := 180,
  V0 := (0, 0, 0, 20),
  V1 := (4, 9, 9, 20),
  V2 := (0, 0, 9, 20),
  V3 := (0, 9, 9, 20),
  B0 := (0, 0, (-20 : Int), 9),
  B1 := (45, 0, 0, 0),
  B2 := (0, (-20 : Int), 20, 0),
  B3 := ((-45 : Int), 20, 0, 0),
  mP0 := [17], mP1 := [22, 28], mP2 := [11, 13],
  mQ0 := [1, 16], mQ1 := [4, 10, 16], mQ2 := [1, 6, 8],
  W0 := [0, 0, 0, 0, 0, 525, 175, 175, 175, 350, 0, 350, 350],
  W1 := [140, 308, 7, 238, 77, 70, 0, 154, 0, 91, 21, 0, 224],
  W2 := [0, 0, 0, 275, 40, 0, 385, 235, 0, 150, 220, 260, 220],
  W3 := [0, 308, 7, 238, 77, 70, 0, 154, 0, 231, 161, 0, 224]
}
theorem cert_r8_t2_ok : checkTetra cert_r8_t2 = true := by decide

def cert_r8_t3 : TetraCert := {
  B := 5, an := 4, ad := 5, kv := 20, Mv := 1, Dtet := 60,
  V0 := (0, 0, 9, 20),
  V1 := (6, 6, 12, 20),
  V2 := (0, 6, 12, 20),
  V3 := (0, 0, 12, 20),
  B0 := (0, 0, (-20 : Int), 12),
  B1 := (10, 0, 0, 0),
  B2 := ((-10 : Int), 10, 0, 0),
  B3 := (0, (-10 : Int), 20, (-9 : Int)),
  mP0 := [21], mP1 := [26], mP2 := [12, 3],
  mQ0 := [16], mQ1 := [2, 16], mQ2 := [5, 6, 9],
  W0 := [0, 0, 6, 3, 11, 6, 5, 3, 7, 10],
  W1 := [6, 6, 6, 6, 2, 0, 2, 0, 4, 4],
  W2 := [0, 6, 6, 6, 2, 0, 8, 6, 4, 4],
  W3 := [0, 0, 6, 6, 8, 0, 8, 0, 10, 10]
}
theorem cert_r8_t3_ok : checkTetra cert_r8_t3 = true := by decide

def cert_r8_t4 : TetraCert := {
  B := 5, an := 4, ad := 5, kv := 40, Mv := 1, Dtet := 600,
  V0 := (0, 0, 18, 40),
  V1 := (12, 12, 24, 40),
  V2 := (0, 12, 24, 40),
  V3 := (0, 15, 18, 40),
  B0 := (0, (-40 : Int), (-20 : Int), 24),
  B1 := (50, 0, 0, 0),
  B2 := ((-50 : Int), 0, 100, (-45 : Int)),
  B3 := (0, 40, (-80 : Int), 36),
  mP0 := [11], mP1 := [21], mP2 := [24, 6],
  mQ0 := [1, 2], mQ1 := [1, 4], mQ2 := [10, 12, 18],
  W0 := [0, 0, 12, 6, 22, 0, 10, 12, 6, 14, 20],
  W1 := [12, 12, 12, 12, 4, 0, 4, 0, 0, 8, 8],
  W2 := [0, 12, 12, 12, 4, 0, 16, 0, 12, 8, 8],
  W3 := [0, 15, 12, 6, 6, 1, 11, 11, 20, 0, 5]
}
theorem cert_r8_t4_ok : checkTetra cert_r8_t4 = true := by decide

def cert_r8_t5 : TetraCert := {
  B := 5, an := 4, ad := 5, kv := 40, Mv := 1, Dtet := 600,
  V0 := (0, 0, 18, 40),
  V1 := (12, 12, 24, 40),
  V2 := (0, 15, 18, 40),
  V3 := (15, 15, 18, 40),
  B0 := (0, (-40 : Int), (-20 : Int), 24),
  B1 := (0, 0, 100, (-45 : Int)),
  B2 := ((-40 : Int), 40, 0, 0),
  B3 := (40, 0, (-80 : Int), 36),
  mP0 := [25, 13], mP1 := [26], mP2 := [3, 20],
  mQ0 := [1, 8], mQ1 := [2, 8, 16], mQ2 := [5, 6, 18],
  W0 := [0, 0, 0, 9, 9, 0, 22, 6, 10, 6, 23, 0, 17],
  W1 := [8, 4, 12, 12, 12, 0, 4, 0, 4, 0, 8, 8, 0],
  W2 := [0, 0, 15, 6, 12, 6, 1, 6, 16, 0, 20, 0, 5],
  W3 := [5, 10, 15, 6, 12, 5, 2, 7, 0, 0, 6, 4, 0]
}
theorem cert_r8_t5_ok : checkTetra cert_r8_t5 = true := by decide

-- ### Certificates for r = 9 (`B = 6`, `a = 11/15`, `h = 7/15`, 7 tetrahedra)

def cert_r9_t0 : TetraCert := {
  B := 6, an := 11, ad := 15, kv := 15, Mv := 24, Dtet := 60,
  V0 := (0, 0, 0, 15),
  V1 := (4, 7, 7, 15),
  V2 := (4, 4, 7, 15),
  V3 := (4, 4, 4, 15),
  B0 := ((-15 : Int), 0, 0, 4),
  B1 := ((-20 : Int), 20, 0, 0),
  B2 := (0, (-20 : Int), 20, 0),
  B3 := (35, 0, (-20 : Int), 0),
  mP0 := [17, 28], mP1 := [41, 28], mP2 := [50, 7],
  mQ0 := [5, 9, 16], mQ1 := [8, 36], mQ2 := [2, 33, 36],
  W0 := [0, 0, 0, 0, 0, 0, 120, 0, 240, 240, 120, 240, 120, 0],
  W1 := [52, 44, 112, 56, 78, 90, 0, 0, 24, 42, 54, 86, 0, 10],
  W2 := [42, 54, 96, 0, 66, 102, 6, 3, 87, 96, 0, 81, 0, 87],
  W3 := [42, 54, 96, 0, 69, 27, 84, 0, 84, 99, 69, 153, 0, 15]
}
theorem cert_r9_t0_ok : checkTetra cert_r9_t0 = true := by decide

def cert_r9_t1 : TetraCert := {
  B := 6, an := 11, ad := 15, kv := 15, Mv := 42, Dtet := 420,
  V0 := (0, 0, 0, 15),
  V1 := (4, 7, 7, 15),
  V2 := (4, 4, 7, 15),
  V3 := (0, 0, 7, 15),
  B0 := (0, 0, (-60 : Int), 28),
  B1 := ((-140 : Int), 140, 0, 0),
  B2 := (245, (-140 : Int), 0, 0),
  B3 := ((-105 : Int), 0, 60, 0),
  mP0 := [28], mP1 := [38, 56], mP2 := [19, 11],
  mQ0 := [4, 8, 16], mQ1 := [12, 18, 20, 32], mQ2 := [1, 2, 24],
  W0 := [0, 0, 0, 0, 0, 180, 360, 90, 0, 90, 180, 360, 360, 270, 0],
  W1 := [168, 162, 132, 150, 144, 42, 0, 0, 6, 0, 0, 162, 162, 0, 6],
  W2 := [168, 119, 49, 147, 147, 168, 0, 0, 0, 0, 0, 168, 161, 42, 91],
  W3 := [0, 0, 0, 147, 147, 336, 0, 0, 0, 0, 0, 336, 161, 161, 308]
}
theorem cert_r9_t1_ok : checkTetra cert_r9_t1 = true := by decide

def cert_r9_t2 : TetraCert := {
  B := 6, an := 11, ad := 15, kv := 15, Mv := 6, Dtet := 420,
  V0 := (0, 0, 0, 15),
  V1 := (4, 7, 7, 15),
  V2 := (0, 0, 7, 15),
  V3 := (0, 7, 7, 15),
  B0 := (0, 0, (-60 : Int), 28),
  B1 := (105, 0, 0, 0),
  B2 := (0, (-60 : Int), 60, 0),
  B3 := ((-105 : Int), 60, 0, 0),
  mP0 := [26], mP1 := [13, 41], mP2 := [52, 38],
  mQ0 := [2, 8, 16], mQ1 := [1, 8], mQ2 := [4, 18, 32],
  W0 := [0, 0, 0, 0, 0, 45, 0, 45, 45, 45, 45, 0, 45],
  W1 := [24, 24, 18, 24, 18, 6, 0, 0, 24, 0, 0, 18, 6],
  W2 := [0, 0, 0, 21, 21, 0, 48, 0, 48, 0, 23, 44, 23],
  W3 := [0, 24, 18, 24, 18, 6, 0, 0, 24, 24, 0, 42, 6]
}
theorem cert_r9_t2_ok : checkTetra cert_r9_t2 = true := by decide

def cert_r9_t3 : TetraCert := {
  B := 6, an := 11, ad := 15, kv := 60, Mv := 7, Dtet := 5700,
  V0 := (0, 0, 28, 60),
  V1 := (19, 19, 38, 60),
  V2 := (0, 19, 38, 60),
  V3 := (0, 0, 38, 60),
  B0 := (0, 0, (-570 : Int), 361),
  B1 := (300, 0, 0, 0),
  B2 := ((-300 : Int), 300, 0, 0),
  B3 := (0, (-300 : Int), 570, (-266 : Int)),
  mP0 := [50], mP1 := [28], mP2 := [10, 37],
  mQ0 := [16], mQ1 := [4, 16], mQ2 := [3, 6, 9, 34, 40],
  W0 := [0, 0, 88, 108, 224, 150, 74, 170, 40, 20, 0, 190],
  W1 := [133, 133, 98, 168, 21, 0, 21, 70, 7, 70, 0, 7],
  W2 := [0, 133, 98, 168, 21, 0, 154, 140, 7, 0, 63, 77],
  W3 := [0, 0, 98, 168, 154, 0, 154, 70, 140, 70, 0, 140]
}
theorem cert_r9_t3_ok : checkTetra cert_r9_t3 = true := by decide

def cert_r9_t4 : TetraCert := {
  B := 6, an := 11, ad := 15, kv := 60, Mv := 14, Dtet := 68400,
  V0 := (0, 0, 28, 60),
  V1 := (19, 19, 38, 60),
  V2 := (0, 19, 38, 60),
  V3 := (0, 24, 28, 60),
  B0 := (0, (-2850 : Int), (-1425 : Int), 1805),
  B1 := (3600, 0, 0, 0),
  B2 := ((-3600 : Int), 0, 6840, (-3192 : Int)),
  B3 := (0, 2850, (-5415 : Int), 2527),
  mP0 := [26, 11], mP1 := [56, 26], mP2 := [17, 38],
  mQ0 := [2, 8], mQ1 := [8, 16, 34], mQ2 := [3, 5, 18, 33, 48],
  W0 := [0, 0, 0, 0, 176, 216, 300, 148, 448, 0, 0, 40, 380, 40, 0, 380],
  W1 := [154, 112, 266, 0, 196, 336, 0, 42, 42, 0, 0, 14, 280, 0, 14, 0],
  W2 := [0, 0, 266, 0, 196, 336, 0, 42, 308, 0, 0, 140, 280, 140, 0, 14],
  W3 := [0, 0, 315, 21, 105, 287, 112, 0, 273, 168, 7, 182, 322, 0, 0, 0]
}
theorem cert_r9_t4_ok : checkTetra cert_r9_t4 = true := by decide

def cert_r9_t5 : TetraCert := {
  B := 6, an := 11, ad := 15, kv := 120, Mv := 70, Dtet := 7200,
  V0 := (0, 0, 56, 120),
  V1 := (43, 43, 66, 120),
  V2 := (0, 48, 56, 120),
  V3 := (48, 48, 56, 120),
  B0 := (0, (-150 : Int), (-75 : Int), 95),
  B1 := (0, 0, 720, (-336 : Int)),
  B2 := ((-150 : Int), 150, 0, 0),
  B3 := (150, 0, (-645 : Int), 301),
  mP0 := [7, 35], mP1 := [44, 52], mP2 := [50, 26, 25],
  mQ0 := [1, 2, 36], mQ1 := [4, 32], mQ2 := [3, 16, 40],
  W0 := [0, 0, 0, 0, 1120, 0, 2800, 560, 2240, 1680, 4480, 0, 2800, 2240, 3360],
  W1 := [3010, 0, 3010, 0, 1975, 720, 1925, 770, 0, 0, 100, 670, 415, 1500, 465],
  W2 := [0, 0, 2856, 504, 784, 616, 2520, 0, 1120, 0, 2632, 1848, 3472, 1568, 0],
  W3 := [2632, 728, 2856, 504, 784, 1736, 1400, 1120, 0, 0, 0, 1120, 112, 1568, 0]
}
theorem cert_r9_t5_ok : checkTetra cert_r9_t5 = true := by decide

def cert_r9_t6 : TetraCert := {
  B := 6, an := 11, ad := 15, kv := 120, Mv := 1, Dtet := 7200,
  V0 := (0, 0, 56, 120),
  V1 := (38, 38, 76, 120),
  V2 := (0, 48, 56, 120),
  V3 := (43, 43, 66, 120),
  B0 := (0, (-150 : Int), (-75 : Int), 95),
  B1 := ((-150 : Int), 0, 645, (-301 : Int)),
  B2 := ((-150 : Int), 150, 0, 0),
  B3 := (300, 0, (-570 : Int), 266),
  mP0 := [22, 21], mP1 := [56, 49], mP2 := [11, 36],
  mQ0 := [4, 16], mQ1 := [16, 32], mQ2 := [5, 6, 33, 34, 40],
  W0 := [0, 0, 0, 0, 48, 8, 40, 24, 64, 0, 40, 0, 0, 40, 40],
  W1 := [38, 0, 38, 0, 48, 28, 0, 6, 6, 0, 22, 0, 18, 2, 2],
  W2 := [0, 0, 40, 8, 48, 8, 8, 8, 32, 32, 32, 40, 0, 0, 0],
  W3 := [40, 3, 40, 3, 48, 18, 11, 0, 2, 9, 16, 0, 18, 0, 0]
}
theorem cert_r9_t6_ok : checkTetra cert_r9_t6 = true := by decide

-- ### Certificates for r = 10 (`B = 7`, `a = 17/25`, `h = 11/25`, 6 tetrahedra)

def cert_r10_t0 : TetraCert := {
  B := 7, an := 17, ad := 25, kv := 25, Mv := 3080, Dtet := 600,
  V0 := (0, 0, 0, 25),
  V1 := (8, 11, 11, 25),
  V2 := (8, 8, 11, 25),
  V3 := (8, 8, 8, 25),
  B0 := ((-75 : Int), 0, 0, 24),
  B1 := ((-200 : Int), 200, 0, 0),
  B2 := (0, (-200 : Int), 200, 0),
  B3 := (275, 0, (-200 : Int), 0),
  mP0 := [84, 38], mP1 := [13, 56], mP2 := [19, 97],
  mQ0 := [4, 18, 66], mQ1 := [8, 33, 36], mQ2 := [1, 34, 66, 80],
  W0 := [0, 0, 0, 0, 0, 0, 49000, 14000, 14000, 49000, 28000, 0, 21000, 21000, 0, 35000],
  W1 := [13035, 11605, 15070, 18810, 17655, 16225, 7480, 0, 1760, 15620, 550, 2310, 0, 0, 18480, 0],
  W2 := [12320, 12320, 5544, 19096, 16940, 16940, 18172, 0, 308, 18480, 0, 0, 8932, 0, 18788, 0],
  W3 := [13530, 11110, 4180, 20460, 13530, 11110, 18700, 0, 9020, 22880, 4840, 0, 13860, 0, 13860, 0]
}
theorem cert_r10_t0_ok : checkTetra cert_r10_t0 = true := by decide

def cert_r10_t1 : TetraCert := {
  B := 7, an := 17, ad := 25, kv := 25, Mv := 9240, Dtet := 6600,
  V0 := (0, 0, 0, 25),
  V1 := (8, 11, 11, 25),
  V2 := (8, 8, 11, 25),
  V3 := (0, 0, 11, 25),
  B0 := (0, 0, (-600 : Int), 264),
  B1 := ((-2200 : Int), 2200, 0, 0),
  B2 := (3025, (-2200 : Int), 0, 0),
  B3 := ((-825 : Int), 0, 600, 0),
  mP0 := [49, 104], mP1 := [38, 13], mP2 := [67, 26],
  mQ0 := [24, 32, 65, 80], mQ1 := [4, 33, 40], mQ2 := [2, 9, 72, 80],
  W0 := [0, 0, 0, 0, 0, 0, 105000, 63000, 63000, 0, 147000, 84000, 0, 147000, 0, 42000, 42000],
  W1 := [39105, 34815, 45210, 56430, 52965, 48675, 0, 20790, 0, 6930, 46860, 0, 8580, 1650, 0, 0, 53790],
  W2 := [36960, 36960, 16632, 57288, 50820, 50820, 0, 54516, 0, 924, 55440, 0, 0, 26796, 0, 0, 56364],
  W3 := [0, 0, 0, 0, 50820, 50820, 0, 129360, 0, 0, 129360, 0, 0, 43120, 93940, 0, 93940]
}
theorem cert_r10_t1_ok : checkTetra cert_r10_t1 = true := by decide

def cert_r10_t2 : TetraCert := {
  B := 7, an := 17, ad := 25, kv := 25, Mv := 18, Dtet := 2200,
  V0 := (0, 0, 0, 25),
  V1 := (8, 11, 11, 25),
  V2 := (0, 0, 11, 25),
  V3 := (0, 11, 11, 25),
  B0 := (0, 0, (-200 : Int), 88),
  B1 := (275, 0, 0, 0),
  B2 := (0, (-200 : Int), 200, 0),
  B3 := ((-275 : Int), 200, 0, 0),
  mP0 := [7, 13], mP1 := [81, 28], mP2 := [106, 58],
  mQ0 := [1, 4], mQ1 := [5, 16, 72], mQ2 := [2, 8, 32, 80],
  W0 := [0, 0, 0, 0, 0, 0, 225, 225, 0, 225, 225, 225, 0, 225, 0],
  W1 := [106, 38, 132, 66, 172, 26, 0, 54, 28, 80, 0, 0, 2, 106, 0],
  W2 := [0, 0, 0, 0, 140, 58, 126, 126, 170, 82, 0, 98, 98, 98, 156],
  W3 := [0, 0, 132, 66, 172, 26, 0, 54, 172, 80, 0, 106, 40, 106, 0]
}
theorem cert_r10_t2_ok : checkTetra cert_r10_t2 = true := by decide

def cert_r10_t3 : TetraCert := {
  B := 7, an := 17, ad := 25, kv := 100, Mv := 21, Dtet := 3300,
  V0 := (0, 0, 44, 100),
  V1 := (33, 33, 66, 100),
  V2 := (0, 33, 66, 100),
  V3 := (0, 0, 66, 100),
  B0 := (0, 0, (-150 : Int), 99),
  B1 := (100, 0, 0, 0),
  B2 := ((-100 : Int), 100, 0, 0),
  B3 := (0, (-100 : Int), 150, (-66 : Int)),
  mP0 := [11], mP1 := [38], mP2 := [49, 76],
  mQ0 := [1, 2], mQ1 := [2, 4, 32], mQ2 := [5, 9, 20, 24, 80, 96],
  W0 := [0, 0, 292, 632, 340, 836, 496, 0, 680, 700, 0, 0, 700, 340, 360],
  W1 := [693, 693, 688, 698, 17, 4, 8, 0, 13, 0, 0, 7, 7, 696, 4],
  W2 := [0, 693, 688, 698, 21, 0, 705, 0, 9, 7, 682, 0, 18, 692, 8],
  W3 := [0, 0, 693, 693, 15, 699, 699, 15, 0, 690, 0, 0, 705, 0, 705]
}
theorem cert_r10_t3_ok : checkTetra cert_r10_t3 = true := by decide

def cert_r10_t4 : TetraCert := {
  B := 7, an := 17, ad := 25, kv := 100, Mv := 168, Dtet := 6600,
  V0 := (0, 0, 44, 100),
  V1 := (33, 33, 66, 100),
  V2 := (0, 33, 66, 100),
  V3 := (0, 44, 44, 100),
  B0 := (0, (-150 : Int), (-75 : Int), 99),
  B1 := (200, 0, 0, 0),
  B2 := ((-200 : Int), 0, 300, (-132 : Int)),
  B3 := (0, 150, (-225 : Int), 99),
  mP0 := [98], mP1 := [11, 22], mP2 := [69, 56],
  mQ0 := [2, 32, 64], mQ1 := [2, 17, 24], mQ2 := [9, 12, 17, 20, 36, 72, 80, 96],
  W0 := [0, 0, 0, 5056, 2336, 1248, 8160, 0, 9408, 0, 0, 0, 2720, 5600, 2720, 160, 5600, 0, 0],
  W1 := [5544, 5544, 0, 5586, 5502, 0, 147, 21, 105, 0, 63, 0, 84, 63, 5523, 0, 0, 42, 0],
  W2 := [0, 5544, 0, 5593, 5495, 0, 168, 0, 5649, 0, 63, 56, 0, 0, 70, 5530, 35, 5565, 0],
  W3 := [0, 5040, 2352, 5544, 1848, 0, 2016, 0, 4032, 840, 4536, 0, 0, 0, 0, 3528, 0, 1848, 4032]
}
theorem cert_r10_t4_ok : checkTetra cert_r10_t4 = true := by decide

def cert_r10_t5 : TetraCert := {
  B := 7, an := 17, ad := 25, kv := 100, Mv := 189, Dtet := 2200,
  V0 := (0, 0, 44, 100),
  V1 := (33, 33, 66, 100),
  V2 := (0, 44, 44, 100),
  V3 := (44, 44, 44, 100),
  B0 := (0, (-50 : Int), (-25 : Int), 33),
  B1 := (0, 0, 100, (-44 : Int)),
  B2 := ((-50 : Int), 50, 0, 0),
  B3 := (50, 0, (-75 : Int), 33),
  mP0 := [81, 104], mP1 := [13, 35], mP2 := [100, 26],
  mQ0 := [9, 33, 48, 64], mQ1 := [1, 6, 10], mQ2 := [6, 12, 20, 34, 40, 48, 66, 80],
  W0 := [0, 0, 0, 0, 2940, 5376, 1638, 0, 0, 8946, 10584, 0, 0, 0, 2772, 6510, 6846, 2436, 0, 0, 336],
  W1 := [6132, 105, 6195, 42, 6188, 6286, 0, 28, 0, 161, 189, 0, 0, 203, 0, 0, 6055, 0, 168, 0, 0],
  W2 := [0, 0, 5670, 2646, 5103, 3213, 0, 0, 0, 2268, 4536, 2079, 3969, 0, 0, 0, 0, 0, 5103, 945, 4536],
  W3 := [4374, 3942, 3402, 4914, 2970, 5346, 0, 0, 864, 1404, 0, 2268, 0, 162, 0, 2106, 0, 0, 0, 0, 0]
}
theorem cert_r10_t5_ok : checkTetra cert_r10_t5 = true := by decide


/-- Partition of `LowPoly ∪ HighPoly` for `r = 8` (`a = 4/5`, `h = 9/20`, 6 tetrahedra). -/
theorem partition_r8 (x y z k : Nat)
    (h : LowPoly 4 5 9 20 x y z k ∨ HighPoly 4 5 9 20 x y z k) :
    inTetra cert_r8_t0 x y z k ∨ inTetra cert_r8_t1 x y z k ∨ inTetra cert_r8_t2 x y z k ∨
    inTetra cert_r8_t3 x y z k ∨ inTetra cert_r8_t4 x y z k ∨ inTetra cert_r8_t5 x y z k := by
  rcases h with hL | hH
  · unfold LowPoly at hL
    by_cases h1 : 4 * z ≤ 9 * x
    · exact Or.inl (by unfold inTetra evalBary cert_r8_t0; dsimp only; omega)
    · by_cases h2 : 4 * y ≤ 9 * x
      · exact Or.inr (Or.inl (by unfold inTetra evalBary cert_r8_t1; dsimp only; omega))
      · exact Or.inr (Or.inr (Or.inl (by unfold inTetra evalBary cert_r8_t2; dsimp only; omega)))
  · unfold HighPoly at hH
    by_cases h1 : 10 * y + 9 * k ≤ 20 * z
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold inTetra evalBary cert_r8_t3; dsimp only; omega))))
    · by_cases h2 : 10 * x + 9 * k ≤ 20 * z
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold inTetra evalBary cert_r8_t4; dsimp only; omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold inTetra evalBary cert_r8_t5; dsimp only; omega)))))

/-- Partition of `LowPoly ∪ HighPoly` for `r = 9` (`a = 11/15`, `h = 7/15`, 7 tetrahedra). -/
theorem partition_r9 (x y z k : Nat)
    (h : LowPoly 11 15 7 15 x y z k ∨ HighPoly 11 15 7 15 x y z k) :
    inTetra cert_r9_t0 x y z k ∨ inTetra cert_r9_t1 x y z k ∨ inTetra cert_r9_t2 x y z k ∨
    inTetra cert_r9_t3 x y z k ∨ inTetra cert_r9_t4 x y z k ∨ inTetra cert_r9_t5 x y z k ∨
    inTetra cert_r9_t6 x y z k := by
  rcases h with hL | hH
  · unfold LowPoly at hL
    by_cases h1 : 4 * z ≤ 7 * x
    · exact Or.inl (by unfold inTetra evalBary cert_r9_t0; dsimp only; omega)
    · by_cases h2 : 4 * y ≤ 7 * x
      · exact Or.inr (Or.inl (by unfold inTetra evalBary cert_r9_t1; dsimp only; omega))
      · exact Or.inr (Or.inr (Or.inl (by unfold inTetra evalBary cert_r9_t2; dsimp only; omega)))
  · unfold HighPoly at hH
    by_cases h1 : 300 * y + 266 * k ≤ 570 * z
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold inTetra evalBary cert_r9_t3; dsimp only; omega))))
    · by_cases h2 : 300 * x + 266 * k ≤ 570 * z
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold inTetra evalBary cert_r9_t4; dsimp only; omega)))))
      · by_cases h3 : 150 * x + 301 * k ≤ 645 * z
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold inTetra evalBary cert_r9_t6; dsimp only; omega))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold inTetra evalBary cert_r9_t5; dsimp only; omega))))))

/-- Partition of `LowPoly ∪ HighPoly` for `r = 10` (`a = 17/25`, `h = 11/25`, 6 tetrahedra). -/
theorem partition_r10 (x y z k : Nat)
    (h : LowPoly 17 25 11 25 x y z k ∨ HighPoly 17 25 11 25 x y z k) :
    inTetra cert_r10_t0 x y z k ∨ inTetra cert_r10_t1 x y z k ∨ inTetra cert_r10_t2 x y z k ∨
    inTetra cert_r10_t3 x y z k ∨ inTetra cert_r10_t4 x y z k ∨ inTetra cert_r10_t5 x y z k := by
  rcases h with hL | hH
  · unfold LowPoly at hL
    by_cases h1 : 8 * z ≤ 11 * x
    · exact Or.inl (by unfold inTetra evalBary cert_r10_t0; dsimp only; omega)
    · by_cases h2 : 8 * y ≤ 11 * x
      · exact Or.inr (Or.inl (by unfold inTetra evalBary cert_r10_t1; dsimp only; omega))
      · exact Or.inr (Or.inr (Or.inl (by unfold inTetra evalBary cert_r10_t2; dsimp only; omega)))
  · unfold HighPoly at hH
    by_cases h1 : 100 * y + 66 * k ≤ 150 * z
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold inTetra evalBary cert_r10_t3; dsimp only; omega))))
    · by_cases h2 : 100 * x + 66 * k ≤ 150 * z
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold inTetra evalBary cert_r10_t4; dsimp only; omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold inTetra evalBary cert_r10_t5; dsimp only; omega)))))

/-- **Main Theorem (`r = 8`, `PropR`):** `f(k, 8) ≤ ⌊4k / 5⌋ + 2` for every `k ≥ 1`. -/
theorem erdos644_r8_4_5 {V : Type u} [DecidableEq V] {H : List V → Prop} {k : Nat}
    (_hk : 0 < k) (hU : Uniform H k) (hP8 : PropR H 8) :
    HasTransversal H (4 * k / 5 + 2) := by
  apply Classical.byContradiction
  intro hNotT
  have hAv : Avoidable H (4 * k / 5 + 2) := avoidable_of_not_hasTransversal hNotT
  rcases exists_restart_good_triple (an := 4) (ad := 5) (hn := 9) (hd := 20)
    (by decide) (by decide) (by decide) (by decide) hU hAv with
    ⟨A, B, C, hHA, hHB, hHC, hgt, hLH⟩
  rcases partition_r8 _ _ _ k hLH with h0 | h1 | h2 | h3 | h4 | h5
  · exact tetra_contradiction cert_r8_t0 cert_r8_t0_ok hU hP8 hAv hHA hHB hHC hgt h0
  · exact tetra_contradiction cert_r8_t1 cert_r8_t1_ok hU hP8 hAv hHA hHB hHC hgt h1
  · exact tetra_contradiction cert_r8_t2 cert_r8_t2_ok hU hP8 hAv hHA hHB hHC hgt h2
  · exact tetra_contradiction cert_r8_t3 cert_r8_t3_ok hU hP8 hAv hHA hHB hHC hgt h3
  · exact tetra_contradiction cert_r8_t4 cert_r8_t4_ok hU hP8 hAv hHA hHB hHC hgt h4
  · exact tetra_contradiction cert_r8_t5 cert_r8_t5_ok hU hP8 hAv hHA hHB hHC hgt h5

/-- **Main Theorem (`r = 8`, `PropRDist`):** `τ(H) ≤ max(7, ⌊4k / 5⌋ + 2)` for every `k ≥ 1`. -/
theorem erdos644_r8_4_5_distinct {V : Type u} [DecidableEq V] {H : List V → Prop} {k : Nat}
    (hk : 0 < k) (hU : Uniform H k) (hP8 : PropRDist H 8) :
    HasTransversal H (natMax 7 (4 * k / 5 + 2)) := by
  apply Classical.byContradiction
  intro hNotT
  have hAv : Avoidable H (natMax 7 (4 * k / 5 + 2)) := avoidable_of_not_hasTransversal hNotT
  have hP8' : PropR H 8 := propR_of_propRDist hk (by decide) (left_le_natMax 7 _) hU hAv hP8
  rcases erdos644_r8_4_5 hk hU hP8' with ⟨T, hndT, hTlen, hThit⟩
  exact hNotT ⟨T, hndT, Nat.le_trans hTlen (right_le_natMax 7 _), hThit⟩

/-- **Main Theorem (`r = 8`, `PropRDist`, `k ≥ 7`):** `τ(H) ≤ ⌊4k / 5⌋ + 2` for every `k ≥ 7`. -/
theorem erdos644_r8_4_5_distinct_ge7 {V : Type u} [DecidableEq V] {H : List V → Prop} {k : Nat}
    (hk7 : 7 ≤ k) (hU : Uniform H k) (hP8 : PropRDist H 8) :
    HasTransversal H (4 * k / 5 + 2) := by
  have h := erdos644_r8_4_5_distinct (by omega) hU hP8
  have hmax : natMax 7 (4 * k / 5 + 2) = 4 * k / 5 + 2 := by unfold natMax; split <;> omega
  rwa [hmax] at h

/-- **Main Theorem (`r = 9`, `PropR`):** `f(k, 9) ≤ ⌊11k / 15⌋ + 2` for every `k ≥ 1`. -/
theorem erdos644_r9_11_15 {V : Type u} [DecidableEq V] {H : List V → Prop} {k : Nat}
    (_hk : 0 < k) (hU : Uniform H k) (hP9 : PropR H 9) :
    HasTransversal H (11 * k / 15 + 2) := by
  apply Classical.byContradiction
  intro hNotT
  have hAv : Avoidable H (11 * k / 15 + 2) := avoidable_of_not_hasTransversal hNotT
  rcases exists_restart_good_triple (an := 11) (ad := 15) (hn := 7) (hd := 15)
    (by decide) (by decide) (by decide) (by decide) hU hAv with
    ⟨A, B, C, hHA, hHB, hHC, hgt, hLH⟩
  rcases partition_r9 _ _ _ k hLH with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact tetra_contradiction cert_r9_t0 cert_r9_t0_ok hU hP9 hAv hHA hHB hHC hgt h0
  · exact tetra_contradiction cert_r9_t1 cert_r9_t1_ok hU hP9 hAv hHA hHB hHC hgt h1
  · exact tetra_contradiction cert_r9_t2 cert_r9_t2_ok hU hP9 hAv hHA hHB hHC hgt h2
  · exact tetra_contradiction cert_r9_t3 cert_r9_t3_ok hU hP9 hAv hHA hHB hHC hgt h3
  · exact tetra_contradiction cert_r9_t4 cert_r9_t4_ok hU hP9 hAv hHA hHB hHC hgt h4
  · exact tetra_contradiction cert_r9_t5 cert_r9_t5_ok hU hP9 hAv hHA hHB hHC hgt h5
  · exact tetra_contradiction cert_r9_t6 cert_r9_t6_ok hU hP9 hAv hHA hHB hHC hgt h6

/-- **Main Theorem (`r = 9`, `PropRDist`):** `τ(H) ≤ max(8, ⌊11k / 15⌋ + 2)` for every `k ≥ 1`. -/
theorem erdos644_r9_11_15_distinct {V : Type u} [DecidableEq V] {H : List V → Prop} {k : Nat}
    (hk : 0 < k) (hU : Uniform H k) (hP9 : PropRDist H 9) :
    HasTransversal H (natMax 8 (11 * k / 15 + 2)) := by
  apply Classical.byContradiction
  intro hNotT
  have hAv : Avoidable H (natMax 8 (11 * k / 15 + 2)) := avoidable_of_not_hasTransversal hNotT
  have hP9' : PropR H 9 := propR_of_propRDist hk (by decide) (left_le_natMax 8 _) hU hAv hP9
  rcases erdos644_r9_11_15 hk hU hP9' with ⟨T, hndT, hTlen, hThit⟩
  exact hNotT ⟨T, hndT, Nat.le_trans hTlen (right_le_natMax 8 _), hThit⟩

/-- **Main Theorem (`r = 9`, `PropRDist`, `k ≥ 9`):** `τ(H) ≤ ⌊11k / 15⌋ + 2` for every `k ≥ 9`. -/
theorem erdos644_r9_11_15_distinct_ge9 {V : Type u} [DecidableEq V] {H : List V → Prop} {k : Nat}
    (hk9 : 9 ≤ k) (hU : Uniform H k) (hP9 : PropRDist H 9) :
    HasTransversal H (11 * k / 15 + 2) := by
  have h := erdos644_r9_11_15_distinct (by omega) hU hP9
  have hmax : natMax 8 (11 * k / 15 + 2) = 11 * k / 15 + 2 := by unfold natMax; split <;> omega
  rwa [hmax] at h

/-- **Main Theorem (`r = 10`, `PropR`):** `f(k, 10) ≤ ⌊17k / 25⌋ + 2` for every `k ≥ 1`. -/
theorem erdos644_r10_17_25 {V : Type u} [DecidableEq V] {H : List V → Prop} {k : Nat}
    (_hk : 0 < k) (hU : Uniform H k) (hP10 : PropR H 10) :
    HasTransversal H (17 * k / 25 + 2) := by
  apply Classical.byContradiction
  intro hNotT
  have hAv : Avoidable H (17 * k / 25 + 2) := avoidable_of_not_hasTransversal hNotT
  rcases exists_restart_good_triple (an := 17) (ad := 25) (hn := 11) (hd := 25)
    (by decide) (by decide) (by decide) (by decide) hU hAv with
    ⟨A, B, C, hHA, hHB, hHC, hgt, hLH⟩
  rcases partition_r10 _ _ _ k hLH with h0 | h1 | h2 | h3 | h4 | h5
  · exact tetra_contradiction cert_r10_t0 cert_r10_t0_ok hU hP10 hAv hHA hHB hHC hgt h0
  · exact tetra_contradiction cert_r10_t1 cert_r10_t1_ok hU hP10 hAv hHA hHB hHC hgt h1
  · exact tetra_contradiction cert_r10_t2 cert_r10_t2_ok hU hP10 hAv hHA hHB hHC hgt h2
  · exact tetra_contradiction cert_r10_t3 cert_r10_t3_ok hU hP10 hAv hHA hHB hHC hgt h3
  · exact tetra_contradiction cert_r10_t4 cert_r10_t4_ok hU hP10 hAv hHA hHB hHC hgt h4
  · exact tetra_contradiction cert_r10_t5 cert_r10_t5_ok hU hP10 hAv hHA hHB hHC hgt h5

/-- **Main Theorem (`r = 10`, `PropRDist`):** `τ(H) ≤ max(9, ⌊17k / 25⌋ + 2)` for every `k ≥ 1`. -/
theorem erdos644_r10_17_25_distinct {V : Type u} [DecidableEq V] {H : List V → Prop} {k : Nat}
    (hk : 0 < k) (hU : Uniform H k) (hP10 : PropRDist H 10) :
    HasTransversal H (natMax 9 (17 * k / 25 + 2)) := by
  apply Classical.byContradiction
  intro hNotT
  have hAv : Avoidable H (natMax 9 (17 * k / 25 + 2)) := avoidable_of_not_hasTransversal hNotT
  have hP10' : PropR H 10 := propR_of_propRDist hk (by decide) (left_le_natMax 9 _) hU hAv hP10
  rcases erdos644_r10_17_25 hk hU hP10' with ⟨T, hndT, hTlen, hThit⟩
  exact hNotT ⟨T, hndT, Nat.le_trans hTlen (right_le_natMax 9 _), hThit⟩

/-- **Main Theorem (`r = 10`, `PropRDist`, `k ≥ 11`):** `τ(H) ≤ ⌊17k / 25⌋ + 2` for every `k ≥ 11`. -/
theorem erdos644_r10_17_25_distinct_ge11 {V : Type u} [DecidableEq V] {H : List V → Prop} {k : Nat}
    (hk11 : 11 ≤ k) (hU : Uniform H k) (hP10 : PropRDist H 10) :
    HasTransversal H (17 * k / 25 + 2) := by
  have h := erdos644_r10_17_25_distinct (by omega) hU hP10
  have hmax : natMax 9 (17 * k / 25 + 2) = 17 * k / 25 + 2 := by unfold natMax; split <;> omega
  rwa [hmax] at h

/-! ## Section 8: Exact Arithmetic Dominance Over Prior Bounds & Axiom Audit -/

theorem r8_4_5_neverWorse_vs_14_17 (k : Nat) : 4 * k / 5 + 2 ≤ 14 * k / 17 + 2 := by omega
theorem r8_4_5_strictFrom43_vs_14_17 (k : Nat) (hk : 43 ≤ k) : 4 * k / 5 + 2 < 14 * k / 17 + 2 := by omega
theorem r8_4_5_neverWorse_vs_xiang (k : Nat) : 4 * k / 5 + 2 ≤ 21 * k / 25 + 2 := by omega
theorem r8_4_5_strictFrom25_vs_xiang (k : Nat) (hk : 25 ≤ k) : 4 * k / 5 + 2 < 21 * k / 25 + 2 := by omega
theorem r9_11_15_neverWorse_vs_3_4 (k : Nat) : 11 * k / 15 + 2 ≤ 3 * k / 4 + 2 := by omega
theorem r9_11_15_strictFrom60_vs_3_4 (k : Nat) (hk : 60 ≤ k) : 11 * k / 15 + 2 < 3 * k / 4 + 2 := by omega
theorem r10_17_25_neverWorse_vs_8_11 (k : Nat) : 17 * k / 25 + 2 ≤ 8 * k / 11 + 2 := by omega
theorem r10_17_25_strictFrom22_vs_8_11 (k : Nat) (hk : 22 ≤ k) : 17 * k / 25 + 2 < 8 * k / 11 + 2 := by omega

#print axioms exists_restart_good_triple
#print axioms exists_int_rounding
#print axioms tetra_contradiction
#print axioms erdos644_r8_4_5
#print axioms erdos644_r8_4_5_distinct
#print axioms erdos644_r8_4_5_distinct_ge7
#print axioms erdos644_r9_11_15
#print axioms erdos644_r9_11_15_distinct
#print axioms erdos644_r9_11_15_distinct_ge9
#print axioms erdos644_r10_17_25
#print axioms erdos644_r10_17_25_distinct
#print axioms erdos644_r10_17_25_distinct_ge11
#print axioms r8_4_5_strictFrom43_vs_14_17
#print axioms r8_4_5_strictFrom25_vs_xiang
#print axioms r9_11_15_strictFrom60_vs_3_4
#print axioms r10_17_25_strictFrom22_vs_8_11

end Erdos644Restart
