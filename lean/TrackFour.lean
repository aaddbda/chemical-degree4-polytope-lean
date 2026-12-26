module
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open SimpleGraph Finset
namespace TrackFour
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem parent (hc : G.Connected) (r v : Fin n) (hv : v ≠ r) :
    ∃ w, G.Adj v w ∧ G.dist w r < G.dist v r := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact (hv rfl).elim
  | @cons u w r h q =>
    refine ⟨_, h, ?_⟩
    have hq := G.dist_le q
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

open scoped Classical in
noncomputable def internal (S : Finset (Fin n)) :=
  G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)

open scoped Classical in
theorem internal_bound (hc : G.Connected) (k : ℕ)
    (he : G.edgeFinset.card + 1 = n + k)
    (S : Finset (Fin n)) (hs : S.Nonempty) :
    (internal G S).card + 1 ≤ S.card + k := by
  obtain ⟨r, hr⟩ := hs
  have h : ∀ v : Fin n, ∃ w, v ∉ S → G.Adj v w ∧ G.dist w r < G.dist v r := by
    intro v
    by_cases hv : v ∈ S
    · exact ⟨r, fun hn => (hn hv).elim⟩
    · obtain ⟨w, hw⟩ := parent G hc r v (by intro e; exact hv (e ▸ hr))
      exact ⟨w, fun _ => hw⟩
  choose p hp using h
  let f : Fin n → Sym2 (Fin n) := fun v => s(v, p v)
  have hin : ∀ v ∈ Sᶜ, f v ∈ G.edgeFinset \ internal G S := by
    intro v hv
    have hn := mem_compl.mp hv
    refine mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr (hp v hn).1, ?_⟩
    intro hm
    exact hn ((mem_filter.mp hm).2 v (by simp [f]))
  have hj : Set.InjOn f (↑Sᶜ : Set (Fin n)) := by
    intro u hu v hv eq
    change s(u, p u) = s(v, p v) at eq
    rcases Sym2.eq_iff.mp eq with heq | ⟨h₁, h₂⟩
    · exact heq.1
    · have a := (hp u (mem_compl.mp hu)).2
      have b := (hp v (mem_compl.mp hv)).2
      rw [h₂] at a
      rw [← h₁] at b
      omega
  have hle := card_le_card_of_injOn f hin hj
  have hsub : internal G S ⊆ G.edgeFinset := filter_subset _ _
  rw [card_sdiff_of_subset hsub, card_compl, Fintype.card_fin] at hle
  have := card_le_card hsub
  omega

theorem degree_subset_bound (hc : G.Connected) (k : ℕ)
    (he : G.edgeFinset.card + 1 = n + k)
    (D : Finset ℕ) (hs : ∃ v, G.degree v ∈ D) :
    (internal G (univ.filter fun v => G.degree v ∈ D)).card + 1 ≤
      (univ.filter fun v => G.degree v ∈ D).card + k := by
  obtain ⟨v, hv⟩ := hs
  exact internal_bound G hc k he _ ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩

/-- Scaled difference between the two attachment patterns, u=1/(lambda+2). -/
noncomputable def gap (u : ℝ) : ℝ := 4 * (Real.sqrt (2 + u) + Real.sqrt (12 + u)) - 21

theorem gap_strict : StrictMonoOn gap (Set.Ici (0 : ℝ)) := by
  intro a ha b _ hab
  change 0 ≤ a at ha
  have h₁ : Real.sqrt (2 + a) < Real.sqrt (2 + b) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h₂ : Real.sqrt (12 + a) < Real.sqrt (12 + b) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  unfold gap
  linarith

theorem gap_root : gap (22513 / 28224) = 0 := by
  have ha : Real.sqrt (2 + (22513 : ℝ) / 28224) = 281 / 168 := by
    rw [show 2 + (22513 : ℝ) / 28224 = (281 / 168 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 281 / 168)]
  have hb : Real.sqrt (12 + (22513 : ℝ) / 28224) = 601 / 168 := by
    rw [show 12 + (22513 : ℝ) / 28224 = (601 / 168 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 601 / 168)]
  unfold gap
  rw [ha, hb]
  norm_num

theorem gap_crossing (x : ℝ) (hx : -1 ≤ x) :
    (0 < gap (1 / (x + 2)) ↔ x < -16802 / 22513) ∧
    (gap (1 / (x + 2)) = 0 ↔ x = -16802 / 22513) ∧
    (gap (1 / (x + 2)) < 0 ↔ -16802 / 22513 < x) := by
  have hp : 0 < x + 2 := by linarith
  have ha : 1 / (x + 2) ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ 1 / (x + 2)
    positivity
  have hb : (22513 / 28224 : ℝ) ∈ Set.Ici (0 : ℝ) := by
    change (0 : ℝ) ≤ 22513 / 28224
    norm_num
  have h₁ := gap_strict.lt_iff_lt hb ha
  have h₂ := gap_strict.eq_iff_eq ha hb
  have h₃ := gap_strict.lt_iff_lt ha hb
  rw [gap_root] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, lt_div_iff₀ hp, div_eq_iff hp.ne', div_lt_iff₀ hp]
  constructor
  · constructor <;> intro h <;> linarith
  constructor <;> constructor <;> intro h <;> linarith

/-- Uniqueness of the cheapest residue representatives before edge penalties. -/
theorem residue_minimum (x y : ℕ) (U V : ℝ) (hu : 0 < U)
    (hv : U < 2 * V) :
    (x + 2 * y) % 3 = 0 ∧ (x ≠ 0 ∨ y ≠ 0) → 0 < (x : ℝ) * U + y * V := by
  rintro ⟨_, h⟩
  have hy : 0 < V := by linarith
  have a : 0 ≤ (x : ℝ) := by positivity
  have b : 0 ≤ (y : ℝ) := by positivity
  rcases h with h | h
  · have h' : 0 < (x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact add_pos_of_pos_of_nonneg (mul_pos h' hu) (mul_nonneg b hy.le)
  · have h' : 0 < (y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact add_pos_of_nonneg_of_pos (mul_nonneg a hu.le) (mul_pos h' hy)

theorem residue_one (x y : ℕ) (U V : ℝ) (hu : 0 < U)
    (hv : U < 2 * V) (hr : (x + 2 * y) % 3 = 1) (he : x ≠ 1 ∨ y ≠ 0) :
    U < (x : ℝ) * U + y * V := by
  have hp : 0 < V := by linarith
  have a : 0 ≤ (x : ℝ) := by positivity
  have b : 0 ≤ (y : ℝ) := by positivity
  rcases (show 2 ≤ x ∨ 2 ≤ y by omega) with h | h
  · have h' : (2 : ℝ) ≤ x := by exact_mod_cast h
    nlinarith [mul_nonneg b hp.le]
  · have h' : (2 : ℝ) ≤ y := by exact_mod_cast h
    nlinarith [mul_nonneg a hu.le]

theorem residue_two (x y : ℕ) (U V : ℝ) (hu : 0 < U)
    (hv : U < 2 * V) (hw : V < 2 * U)
    (hr : (x + 2 * y) % 3 = 2) (he : x ≠ 0 ∨ y ≠ 1) :
    V < (x : ℝ) * U + y * V := by
  have hp : 0 < V := by linarith
  have a : 0 ≤ (x : ℝ) := by positivity
  have b : 0 ≤ (y : ℝ) := by positivity
  rcases (show 2 ≤ x ∨ 2 ≤ y by omega) with h | h
  · have h' : (2 : ℝ) ≤ x := by exact_mod_cast h
    nlinarith [mul_nonneg b hp.le]
  · have h' : (2 : ℝ) ≤ y := by exact_mod_cast h
    nlinarith [mul_nonneg a hu.le]

/-! ### Additional analytic and arithmetic certificates for Theorems 6, 7, and the asymptotic phase diagram -/

theorem tree_penalty_lt_one (u : ℝ) (hu : u ≤ 1) :
    2 * (Real.sqrt (2 + u) - 3 / 2) < 1 := by
  have h : Real.sqrt (2 + u) < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]; linarith
  linarith

theorem sparse_penalty_lt_one (u : ℝ) (hu : u ≤ 1) :
    4 * (Real.sqrt (6 + u) - 5 / 2) < 1 := by
  have h : Real.sqrt (6 + u) < 11 / 4 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 11 / 4)]; linarith
  linarith

theorem dense_penalty_lt_one (u : ℝ) (hu : u ≤ 1) :
    6 * (Real.sqrt (12 + u) - 7 / 2) < 1 := by
  have h : Real.sqrt (12 + u) < 11 / 3 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 11 / 3)]; linarith
  linarith

/-- Integer subset-excess verification for the dense minimum construction in Theorem 6 (`2s > n`). -/
theorem dense_excess_bounds (n s q : ℤ)
    (_hdense : n < 2 * s) (_hsle : s ≤ n) (hq2 : 2 ≤ q)
    (h3 : q ≤ 3 * (2 * n - 2 * s)) (h4 : q ≤ 4 * (2 * s - n))
    (he3_even : 2 ∣ (3 * (2 * n - 2 * s) - q))
    (he4_even : 2 ∣ (4 * (2 * s - n) - q)) :
    let a3 := 2 * n - 2 * s
    let a4 := 2 * s - n
    let e3 := (3 * a3 - q) / 2 - a3 + 1
    let e4 := (4 * a4 - q) / 2 - a4 + 1
    e3 + e4 ≤ s + 1 ∧ e3 ≤ s ∧ e4 ≤ s := by
  dsimp only
  omega

/-- Degree-sum nonnegativity check `h ≥ s` ensuring `m₁₄ = 2h + y - 2s ≥ 0` in Theorem 6. -/
theorem max_h_ge_s (n s h d : ℤ)
    (hs : s ≤ n) (hd2 : d ≤ 2) (hdef : 3 * h + d = n + 2 * s) :
    s ≤ h := by
  omega

/-- Exact asymptotic maximum transition on `P⁰` at `u₀ = (116 + 32√22)/81` (`λ₀ = (8√22 - 85)/28`). -/
theorem asymptotic_crossing_root :
    let u0 := (116 + 32 * Real.sqrt 22) / 81
    Real.sqrt (4 + 9 * u0) + 8 = 3 * Real.sqrt (8 + 4 * u0) ∧
    81 * u0 ^ 2 - 232 * u0 - 112 = 0 := by
  have h22 : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  have h22_nn : 0 ≤ Real.sqrt 22 := Real.sqrt_nonneg 22
  dsimp only
  have hpoly : 81 * ((116 + 32 * Real.sqrt 22) / 81) ^ 2 -
      232 * ((116 + 32 * Real.sqrt 22) / 81) - 112 = 0 := by
    linear_combination (1024 / 81 : ℝ) * h22
  have h4 : 0 ≤ 4 + 9 * ((116 + 32 * Real.sqrt 22) / 81) := by positivity
  have h8 : 0 ≤ 8 + 4 * ((116 + 32 * Real.sqrt 22) / 81) := by positivity
  have hsq1 : Real.sqrt (4 + 9 * ((116 + 32 * Real.sqrt 22) / 81)) ^ 2 =
      4 + 9 * ((116 + 32 * Real.sqrt 22) / 81) := Real.sq_sqrt h4
  have hsq2 : Real.sqrt (8 + 4 * ((116 + 32 * Real.sqrt 22) / 81)) ^ 2 =
      8 + 4 * ((116 + 32 * Real.sqrt 22) / 81) := Real.sq_sqrt h8
  have hstep1 : 16 * Real.sqrt (4 + 9 * ((116 + 32 * Real.sqrt 22) / 81)) =
      27 * ((116 + 32 * Real.sqrt 22) / 81) + 4 := by
    have hpos : 0 ≤ 27 * ((116 + 32 * Real.sqrt 22) / 81) + 4 := by positivity
    have hsq_eq : (16 * Real.sqrt (4 + 9 * ((116 + 32 * Real.sqrt 22) / 81))) ^ 2 =
        (27 * ((116 + 32 * Real.sqrt 22) / 81) + 4) ^ 2 := by
      linear_combination 256 * hsq1 - 9 * hpoly
    nlinarith [Real.sqrt_nonneg (4 + 9 * ((116 + 32 * Real.sqrt 22) / 81))]
  have hsq_both : (Real.sqrt (4 + 9 * ((116 + 32 * Real.sqrt 22) / 81)) + 8) ^ 2 =
      (3 * Real.sqrt (8 + 4 * ((116 + 32 * Real.sqrt 22) / 81))) ^ 2 := by
    linear_combination hsq1 - 9 * hsq2 + hstep1
  refine ⟨?_, hpoly⟩
  nlinarith [Real.sqrt_nonneg (4 + 9 * ((116 + 32 * Real.sqrt 22) / 81)),
             Real.sqrt_nonneg (8 + 4 * ((116 + 32 * Real.sqrt 22) / 81))]

theorem asymptotic_crossing_lambda :
    let u0 := (116 + 32 * Real.sqrt 22) / 81
    1 / u0 - 2 = (8 * Real.sqrt 22 - 85) / 28 := by
  have h22 : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  have h22_nn : 0 ≤ Real.sqrt 22 := Real.sqrt_nonneg 22
  dsimp only
  have hne : (116 + 32 * Real.sqrt 22) / 81 ≠ 0 := by positivity
  field_simp [hne]
  linear_combination -256 * h22

/-- Strict positivity of the normalized degree-2 loss `U` on `u ∈ (1/4, 1]`. -/
theorem U_pos_on_interval (u : ℝ) (hl : 1 / 4 < u) (hu : u ≤ 1) :
    0 < 2 * (Real.sqrt (4 + 9 * u) + 8) / 3 - 2 * Real.sqrt (8 + 4 * u) := by
  have hsq1 : Real.sqrt (4 + 9 * u) ^ 2 = 4 + 9 * u := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt (8 + 4 * u) ^ 2 = 8 + 4 * u := Real.sq_sqrt (by linarith)
  have hrt1 : 0 ≤ Real.sqrt (4 + 9 * u) := Real.sqrt_nonneg _
  have hrt2 : 0 ≤ Real.sqrt (8 + 4 * u) := Real.sqrt_nonneg _
  have hinner : 0 < 16 * Real.sqrt (4 + 9 * u) - (27 * u + 4) := by
    have hdiff : 0 < 256 * (4 + 9 * u) - (27 * u + 4) ^ 2 := by nlinarith
    nlinarith
  have hsq_diff : 0 < (Real.sqrt (4 + 9 * u) + 8) ^ 2 - (3 * Real.sqrt (8 + 4 * u)) ^ 2 := by
    nlinarith
  nlinarith

/-- Strict positivity of the normalized edge penalties `P₂₂`, `P₂₃`, `P₃₃` on `u ∈ (1/4, 1]`. -/
theorem P22_pos (u : ℝ) (hl : 1 / 4 < u) (_hu : u ≤ 1) :
    0 < 2 * Real.sqrt (8 + 4 * u) - 6 := by
  have h : 3 < Real.sqrt (8 + 4 * u) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linarith
  linarith

theorem P23_pos (u : ℝ) (hl : 1 / 4 < u) (_hu : u ≤ 1) :
    0 < Real.sqrt (8 + 4 * u) + Real.sqrt (12 + u) - Real.sqrt (6 + u) - 4 := by
  have h2 : 7 / 2 < Real.sqrt (12 + u) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 2)]; linarith
  have hsq1 : Real.sqrt (8 + 4 * u) ^ 2 = 8 + 4 * u := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt (6 + u) ^ 2 = 6 + u := Real.sq_sqrt (by linarith)
  have hdiff : 1 / 2 < Real.sqrt (8 + 4 * u) - Real.sqrt (6 + u) := by
    have hrt1 : 0 ≤ Real.sqrt (8 + 4 * u) := Real.sqrt_nonneg _
    have hrt2 : 0 ≤ Real.sqrt (6 + u) := Real.sqrt_nonneg _
    have hprod_pos : 0 < (4 * u - 1) * (36 * u + 47) := mul_pos (by linarith) (by linarith)
    have h1 : 8 * Real.sqrt (8 + 4 * u) * Real.sqrt (6 + u) < 55 + 20 * u := by
      have hsq : (8 * Real.sqrt (8 + 4 * u) * Real.sqrt (6 + u)) ^ 2 < (55 + 20 * u) ^ 2 := by
        nlinarith
      nlinarith
    have hsq_half : (1 / 2 : ℝ) ^ 2 < (Real.sqrt (8 + 4 * u) - Real.sqrt (6 + u)) ^ 2 := by
      nlinarith
    have hsub_nn : 0 ≤ Real.sqrt (8 + 4 * u) - Real.sqrt (6 + u) := by
      nlinarith
    nlinarith
  linarith

theorem P33_pos (u : ℝ) (hl : 1 / 4 < u) (_hu : u ≤ 1) :
    0 < 2 * Real.sqrt (12 + u) - 7 := by
  have h : 7 / 2 < Real.sqrt (12 + u) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 2)]; linarith
  linarith

end TrackFour
