module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Six standard deviations suffice (Spencer's theorem)

For every `n` and every family of `n` subsets `S₁, …, Sₙ` of `{1, …, n}` there is a colouring
`χ : {1, …, n} → {-1, +1}` with `|∑ j ∈ Sᵢ, χ j| ≤ 6 * √n` for every `i`
(J. Spencer, *Six standard deviations suffice*, Trans. Amer. Math. Soc. 289 (1985), 679–706).
The proof below gives the constant `5.7`.

## Outline of the proof

Colourings of a finite type `ι` are functions `ω : ι → Bool`, with signs `sgn (ω j) = ±1`.

* **Few sets** (`small_case`, `n ≤ 2 ^ 20`).  Hoeffding's bound for the moment generating
  function of a Rademacher sum (`mgf_le`, from `cosh x ≤ exp (x² / 2)`) shows that the average of
  `∑ i, (exp (l * Zᵢ) + exp (-l * Zᵢ))` over all colourings is at most `2 * n * exp 18` for
  `l = 6 / √n`; a colouring at most the average has `l * |Zᵢ| ≤ 36` since `2 * n ≤ exp 18`.

* **Partial colouring** (`partial_coloring`).  Given `N` sets on `m` points, `1024 ≤ m ≤ N`,
  there are two colourings `ω, ω'` which agree on fewer than `m / 4` points and whose half
  difference has sum at most `√(4 + log (N / m)) * √m` on every set.  The three ingredients:
  1. *Entropy method* (`gibbs`, `exists_large_fiber`).  Encode a colouring by its weight and, for
     every set, by the bucket (of width `2θ`, `θ = 2 * √(4 + log (N / m)) * √m`) of the signed
     sum `Z = ∑ j, (±1) * sgn (ω j)`, with `+1` on the set and `-1` off it.  A weighted
     pigeonhole principle (Gibbs' inequality for a product of geometric distributions) gives a
     fibre of the code of size more than `2 ^ m * exp (-m / 32)`; the expected bucket index is
     bounded directly by the moment generating function, with no tail sums.
  2. *Linear algebra bound* (`card_le_of_inner_mem`).  The members of a fibre have equal
     weights, so their pairwise inner products are `m - 4k`.  If all of them had `1 ≤ k ≤ r`, the
     polynomials `∏ d, (⟨x, ·⟩ - d)` would be linearly independent members of the span of the
     characters of at most `r` coordinates, so the fibre would have at most as many elements as
     there are subsets of size at most `r`.
  3. *Counting* (`card_small_sets`, `log_le_of_mul_le`).  For `r = ⌊3m/8⌋` the number of such
     subsets is at most `2 ^ m * exp (-m / 32)`.
  Hence two members of the fibre differ on more than `3m/4` points, and having equal buckets and
  equal weights their difference has small sum on every set (the sum over a set is a quarter
  of the difference of the signed sums).

* **Iteration** (`coloring_aux`).  Strong induction on the number `m` of uncoloured points with
  the potential `√m * (4.7 + log (n / m) / 2) + 1024` (`potential_step`): while `m ≥ 1024` a
  round of partial colouring fixes the points where the two colourings differ, and the fewer
  than `1024 ≤ √n` remaining points are coloured arbitrarily.
-/

/- ## Signs of Boolean colourings and the moment generating function -/

namespace SpencerSix

open Finset

/-- The sign `±1` attached to a Boolean value. -/
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sgn_true : sgn true = 1 := by simp [sgn]

@[simp] theorem sgn_false : sgn false = -1 := by simp [sgn]

theorem sgn_eq_or (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp

variable {ι : Type*} [Fintype ι]

/-- The number of coordinates coloured `true`. -/
def wt (ω : ι → Bool) : ℕ := (univ.filter (fun j => ω j = true)).card

theorem wt_le (ω : ι → Bool) : wt ω ≤ Fintype.card ι := Finset.card_le_univ _

theorem sum_sgn (ω : ι → Bool) : ∑ j, sgn (ω j) = 2 * (wt ω : ℝ) - Fintype.card ι := by
  have h : ∀ j, sgn (ω j) = 2 * (if ω j = true then (1 : ℝ) else 0) - 1 := by
    intro j; cases ω j <;> norm_num
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [wt]

/-- The inner product of two sign vectors counts agreements. -/
theorem inner_eq_agree (x y : ι → Bool) :
    ∑ j, sgn (x j) * sgn (y j) =
      2 * ((univ.filter (fun j => x j = y j)).card : ℝ) - Fintype.card ι := by
  have h : ∀ j, sgn (x j) * sgn (y j) = 2 * (if x j = y j then (1 : ℝ) else 0) - 1 := by
    intro j; cases x j <;> cases y j <;> norm_num
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

/-- For two colourings of the same weight the inner product is `m - 4k`. -/
theorem inner_eq_of_wt_eq (x y : ι → Bool) (h : wt x = wt y) :
    ∑ j, sgn (x j) * sgn (y j) =
      Fintype.card ι - 4 * ((univ.filter (fun j => x j = true ∧ y j = false)).card : ℝ) := by
  have hp : ∀ j, sgn (x j) * sgn (y j) =
      1 - 4 * (if x j = true ∧ y j = false then (1 : ℝ) else 0) + (sgn (x j) - sgn (y j)) := by
    intro j; cases x j <;> cases y j <;> norm_num
  simp_rw [hp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_sgn, sum_sgn, h,
    ← Finset.mul_sum, Finset.sum_boole]
  simp

/-- Hoeffding's bound for the moment generating function of a Rademacher sum. -/
theorem mgf_le [DecidableEq ι] (c : ι → ℝ) (hc : ∀ j, |c j| ≤ 1) (l : ℝ) :
    ∑ ω : ι → Bool, Real.exp (l * ∑ j, c j * sgn (ω j)) ≤
      2 ^ Fintype.card ι * Real.exp (Fintype.card ι * l ^ 2 / 2) := by
  have h1 : ∀ ω : ι → Bool,
      Real.exp (l * ∑ j, c j * sgn (ω j)) = ∏ j, Real.exp (l * c j * sgn (ω j)) := by
    intro ω
    rw [← Real.exp_sum, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun j _ => by ring)
  have h2 : ∑ ω : ι → Bool, ∏ j, Real.exp (l * c j * sgn (ω j)) =
      ∏ j, ∑ b : Bool, Real.exp (l * c j * sgn b) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h3 : ∀ j, ∑ b : Bool, Real.exp (l * c j * sgn b) ≤ 2 * Real.exp (l ^ 2 / 2) := by
    intro j
    have hcosh := Real.cosh_le_exp_half_sq (l * c j)
    rw [Real.cosh_eq] at hcosh
    have hsq : (l * c j) ^ 2 / 2 ≤ l ^ 2 / 2 := by
      have hc1 : c j ^ 2 ≤ 1 := by
        have := abs_le.mp (hc j)
        nlinarith
      nlinarith [sq_nonneg l]
    have := Real.exp_le_exp.mpr hsq
    simp only [Fintype.sum_bool, sgn_true, sgn_false, mul_one, mul_neg]
    linarith
  simp_rw [h1]
  rw [h2]
  calc ∏ j, ∑ b : Bool, Real.exp (l * c j * sgn b)
      ≤ ∏ _j : ι, (2 * Real.exp (l ^ 2 / 2)) :=
        Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun b _ => (Real.exp_pos _).le)
          (fun j _ => h3 j)
    _ = 2 ^ Fintype.card ι * Real.exp (Fintype.card ι * l ^ 2 / 2) := by
        rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Real.exp_nat_mul]
        congr 2; ring

end SpencerSix

/- ## A weighted pigeonhole principle (Gibbs' inequality) -/

namespace SpencerSix

open Finset

/-- The product weights of the fibres of `g`, each spread evenly over its fibre, have total mass
at most `1`: the total is the weight of the image of `g`, which sits inside a product set. -/
theorem gb_sum_div_le_one {Ω P : Type*} [Fintype Ω] [Fintype P] [DecidableEq P]
    (g : Ω → P → ℕ) (f : P → ℕ → ℝ) (hf : ∀ p k, 0 < f p k)
    (hsum : ∀ p, ∑ k ∈ univ.image (fun ω => g ω p), f p k ≤ 1) :
    ∑ ω, (∏ p, f p (g ω p)) / ((univ.filter (fun ω' => g ω' = g ω)).card : ℝ) ≤ 1 := by
  have h1 : ∑ c ∈ univ.image g, ∏ p, f p (c p) =
      ∑ ω, (∏ p, f p (g ω p)) / ((univ.filter (fun ω' => g ω' = g ω)).card : ℝ) := by
    refine sum_image' _ fun ω _ => ?_
    have hpos : (0 : ℝ) < ((univ.filter (fun ω' => g ω' = g ω)).card : ℝ) :=
      Nat.cast_pos.2 (card_pos.2 ⟨ω, mem_filter.2 ⟨mem_univ ω, rfl⟩⟩)
    have h2 : ∀ j ∈ univ.filter (fun ω' => g ω' = g ω),
        (∏ p, f p (g j p)) / ((univ.filter (fun ω' => g ω' = g j)).card : ℝ) =
          (∏ p, f p (g ω p)) / ((univ.filter (fun ω' => g ω' = g ω)).card : ℝ) := by
      intro j hj
      rw [(mem_filter.1 hj).2]
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']
  rw [← h1]
  calc ∑ c ∈ univ.image g, ∏ p, f p (c p)
      ≤ ∑ c ∈ Fintype.piFinset (fun p => univ.image (fun ω => g ω p)), ∏ p, f p (c p) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ => prod_nonneg fun p _ => (hf p _).le
        intro c hc
        obtain ⟨ω, -, rfl⟩ := mem_image.1 hc
        exact Fintype.mem_piFinset.2 fun p => mem_image_of_mem _ (mem_univ ω)
    _ = ∏ p, ∑ k ∈ univ.image (fun ω => g ω p), f p k := (prod_univ_sum _ _).symm
    _ ≤ 1 := prod_le_one₀ (fun p _ => sum_nonneg fun k _ => (hf p k).le) fun p _ => hsum p

/-- Gibbs' inequality: if positive reals `a ω`, divided by positive naturals `n ω ≤ m`, sum to at
most `1`, then the sum of `Real.log (a ω)` is at most `card Ω * Real.log (m / card Ω)`. -/
theorem gb_sum_log_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (a : Ω → ℝ) (n : Ω → ℕ) (m : ℕ)
    (ha : ∀ ω, 0 < a ω) (hn : ∀ ω, 0 < n ω) (hm : ∀ ω, n ω ≤ m)
    (h : ∑ ω, a ω / n ω ≤ 1) :
    ∑ ω, Real.log (a ω) ≤ Fintype.card Ω * Real.log (m / Fintype.card Ω) := by
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  have hpt : ∀ ω, Real.log (a ω) ≤
      Real.log (m / Fintype.card Ω) + (Fintype.card Ω * (a ω / n ω) - 1) := by
    intro ω
    have hb : (0 : ℝ) < n ω / Fintype.card Ω := div_pos (Nat.cast_pos.2 (hn ω)) hN
    have h1 := Real.log_le_sub_one_of_pos (div_pos (ha ω) hb)
    rw [Real.log_div (ha ω).ne' hb.ne', div_div_eq_mul_div, mul_comm (a ω), mul_div_assoc] at h1
    have h2 : Real.log (n ω / Fintype.card Ω) ≤ Real.log (m / Fintype.card Ω) :=
      Real.log_le_log hb (div_le_div_of_nonneg_right (Nat.cast_le.2 (hm ω)) hN.le)
    linarith
  calc ∑ ω, Real.log (a ω)
      ≤ ∑ ω : Ω, (Real.log (m / Fintype.card Ω) + (Fintype.card Ω * (a ω / n ω) - 1)) :=
        sum_le_sum fun ω _ => hpt ω
    _ = Fintype.card Ω * Real.log (m / Fintype.card Ω) +
          (Fintype.card Ω * ∑ ω, a ω / n ω - Fintype.card Ω) := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const, card_univ,
          nsmul_eq_mul, nsmul_eq_mul, mul_one]
    _ ≤ Fintype.card Ω * Real.log (m / Fintype.card Ω) := by
        linarith [mul_le_mul_of_nonneg_left h hN.le]

/-- Weighted pigeonhole principle: if the product weights `f` are sub-probabilities on the values
of each coordinate of `g`, some fibre of `g` is at least as large as the geometric mean of the
weights predicts. -/
theorem gibbs {Ω P : Type*} [Fintype Ω] [Nonempty Ω] [Fintype P] [DecidableEq P]
    (g : Ω → P → ℕ) (f : P → ℕ → ℝ) (hf : ∀ p k, 0 < f p k)
    (hsum : ∀ p, ∑ k ∈ univ.image (fun ω => g ω p), f p k ≤ 1) :
    ∃ ω₀ : Ω, ∑ ω, ∑ p, Real.log (f p (g ω p)) ≤
      Fintype.card Ω *
        Real.log ((univ.filter (fun ω => g ω = g ω₀)).card / Fintype.card Ω) := by
  obtain ⟨ω₀, -, hmax⟩ := exists_max_image univ
    (fun ω => (univ.filter (fun ω' => g ω' = g ω)).card) univ_nonempty
  refine ⟨ω₀, ?_⟩
  calc ∑ ω, ∑ p, Real.log (f p (g ω p)) = ∑ ω, Real.log (∏ p, f p (g ω p)) :=
        sum_congr rfl fun ω _ => (Real.log_prod fun p _ => (hf p _).ne').symm
    _ ≤ _ := gb_sum_log_le (fun ω => ∏ p, f p (g ω p))
        (fun ω => (univ.filter (fun ω' => g ω' = g ω)).card)
        (univ.filter (fun ω' => g ω' = g ω₀)).card (fun ω => prod_pos fun p _ => hf p _)
        (fun ω => card_pos.2 ⟨ω, mem_filter.2 ⟨mem_univ ω, rfl⟩⟩) (fun ω => hmax ω (mem_univ ω))
        (gb_sum_div_le_one g f hf hsum)

end SpencerSix

/- ## The linear algebra bound for sets of colourings with few inner products -/

namespace SpencerSix

open Finset

/-- The character of the Boolean cube attached to a set `T` of coordinates. -/
noncomputable def la_chi {ι : Type*} (T : Finset ι) (ω : ι → Bool) : ℝ := ∏ j ∈ T, sgn (ω j)

/-- The span of the characters attached to the sets of at most `r` coordinates. -/
noncomputable def la_span (ι : Type*) (r : ℕ) : Submodule ℝ ((ι → Bool) → ℝ) :=
  Submodule.span ℝ (Set.range fun T : {T : Finset ι // T.card ≤ r} => la_chi T.1)

theorem la_chi_mem {ι : Type*} {r : ℕ} (T : Finset ι) (hT : T.card ≤ r) :
    la_chi T ∈ la_span ι r :=
  Submodule.subset_span ⟨⟨T, hT⟩, rfl⟩

theorem la_span_mono {ι : Type*} {r s : ℕ} (hrs : r ≤ s) : la_span ι r ≤ la_span ι s :=
  Submodule.span_le.2 (by rintro _ ⟨T, rfl⟩; exact la_chi_mem T.1 (T.2.trans hrs))

/-- The span of the characters of at most `r` coordinates has dimension at most the number of
sets of at most `r` coordinates. -/
theorem la_finrank_span_le (ι : Type*) [Fintype ι] (r : ℕ) :
    Module.finrank ℝ (la_span ι r) ≤ (univ.filter (fun T : Finset ι => T.card ≤ r)).card := by
  rw [← Fintype.card_subtype]
  exact finrank_range_le_card (R := ℝ) (fun T : {T : Finset ι // T.card ≤ r} => la_chi T.1)

/-- Multiplying by a coordinate function raises the degree by at most one. -/
theorem la_coord_mul_mem {ι : Type*} (j : ι) {r : ℕ} {g : (ι → Bool) → ℝ}
    (hg : g ∈ la_span ι r) : (fun ω : ι → Bool => sgn (ω j)) * g ∈ la_span ι (r + 1) := by
  classical
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨T, rfl⟩ := hf
    by_cases hj : j ∈ T.1
    · have he : (fun ω : ι → Bool => sgn (ω j)) * la_chi T.1 = la_chi (T.1.erase j) := by
        funext ω
        simp only [Pi.mul_apply, la_chi]
        rw [← Finset.mul_prod_erase T.1 _ hj, ← mul_assoc, sgn_mul_self, one_mul]
      rw [he]
      exact la_chi_mem _ (Finset.card_erase_le.trans (T.2.trans (Nat.le_succ r)))
    · have he : (fun ω : ι → Bool => sgn (ω j)) * la_chi T.1 = la_chi (insert j T.1) := by
        funext ω
        simp only [Pi.mul_apply, la_chi]
        rw [Finset.prod_insert hj]
      rw [he]
      exact la_chi_mem _ (by rw [Finset.card_insert_of_notMem hj]; exact Nat.succ_le_succ T.2)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [mul_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hf

/-- Multiplying by an affine function raises the degree by at most one. -/
theorem la_affine_mul_mem {ι : Type*} [Fintype ι] (x : ι → Bool) (d : ℝ) {r : ℕ}
    {g : (ι → Bool) → ℝ} (hg : g ∈ la_span ι r) :
    (fun ω : ι → Bool => (∑ j, sgn (x j) * sgn (ω j)) - d) * g ∈ la_span ι (r + 1) := by
  have he : (fun ω : ι → Bool => (∑ j, sgn (x j) * sgn (ω j)) - d) * g =
      ∑ j, sgn (x j) • ((fun ω : ι → Bool => sgn (ω j)) * g) - d • g := by
    funext ω
    simp only [Pi.mul_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_mul, mul_assoc]
  rw [he]
  exact Submodule.sub_mem _
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (la_coord_mul_mem j hg))
    (Submodule.smul_mem _ _ (la_span_mono (Nat.le_succ r) hg))

/-- A product of `S.card` affine functions is a combination of characters of at most `S.card`
coordinates. -/
theorem la_prod_mem {ι : Type*} [Fintype ι] (x : ι → Bool) (S : Finset ℝ) :
    (fun ω : ι → Bool => ∏ d ∈ S, ((∑ j, sgn (x j) * sgn (ω j)) - d)) ∈ la_span ι S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have he : (fun ω : ι → Bool => ∏ d ∈ (∅ : Finset ℝ), ((∑ j, sgn (x j) * sgn (ω j)) - d)) =
        la_chi ∅ := by
      funext ω
      simp [la_chi]
    rw [he]
    exact la_chi_mem ∅ (Finset.card_empty.trans_le (Nat.zero_le _))
  | insert a S ha ih =>
    have he : (fun ω : ι → Bool => ∏ d ∈ insert a S, ((∑ j, sgn (x j) * sgn (ω j)) - d)) =
        (fun ω : ι → Bool => (∑ j, sgn (x j) * sgn (ω j)) - a) *
          fun ω : ι → Bool => ∏ d ∈ S, ((∑ j, sgn (x j) * sgn (ω j)) - d) := by
      funext ω
      rw [Finset.prod_insert ha]
      rfl
    rw [he, Finset.card_insert_of_notMem ha]
    exact la_affine_mul_mem x a ih

/-- The polynomials attached to the members of the family are linearly independent. -/
theorem la_linearIndependent {ι : Type*} [Fintype ι] (F : Finset (ι → Bool)) (D : Finset ℝ)
    (hD : (Fintype.card ι : ℝ) ∉ D)
    (h : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∑ j, sgn (x j) * sgn (y j) ∈ D) :
    LinearIndependent ℝ (fun (x : F) (ω : ι → Bool) =>
      ∏ d ∈ D, ((∑ j, sgn (x.1 j) * sgn (ω j)) - d)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg y
  have hy := congrFun hg y.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy
  have hoff : ∀ x : F, x ≠ y →
      g x * ∏ d ∈ D, ((∑ j, sgn (x.1 j) * sgn (y.1 j)) - d) = 0 := by
    intro x hxy
    rw [Finset.prod_eq_zero (h x.1 x.2 y.1 y.2 fun e => hxy (Subtype.ext e)) (sub_self _),
      mul_zero]
  rw [Finset.sum_eq_single y (fun x _ hxy => hoff x hxy)
    (fun hy' => absurd (Finset.mem_univ y) hy')] at hy
  have hyy : ∑ j, sgn (y.1 j) * sgn (y.1 j) = (Fintype.card ι : ℝ) := by
    simp only [sgn_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hyy] at hy
  refine (mul_eq_zero.1 hy).resolve_right (Finset.prod_ne_zero_iff.2 fun d hd => sub_ne_zero.2 ?_)
  rintro rfl
  exact hD hd

/-- If the pairwise inner products of the sign vectors of a family `F` of colourings take values
in a finite set `D` not containing `card ι`, then `F` has at most as many members as there are
subsets of `ι` of size at most `D.card`. -/
theorem card_le_of_inner_mem {ι : Type*} [Fintype ι] (F : Finset (ι → Bool)) (D : Finset ℝ)
    (hD : (Fintype.card ι : ℝ) ∉ D)
    (h : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∑ j, sgn (x j) * sgn (y j) ∈ D) :
    F.card ≤ (univ.filter (fun T : Finset ι => T.card ≤ D.card)).card := by
  calc F.card = Fintype.card F := (Fintype.card_coe F).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun (x : F) (ω : ι → Bool) =>
          ∏ d ∈ D, ((∑ j, sgn (x.1 j) * sgn (ω j)) - d))) :=
        (finrank_span_eq_card (la_linearIndependent F D hD h)).symm
    _ ≤ Module.finrank ℝ (la_span ι D.card) :=
        Submodule.finrank_mono
          (Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact la_prod_mem x.1 D))
    _ ≤ (univ.filter (fun T : Finset ι => T.card ≤ D.card)).card := la_finrank_span_le ι D.card

/-- A Chernoff-type bound for the number of small subsets. -/
theorem card_small_sets {ι : Type*} [Fintype ι] (r : ℕ) (hr : r ≤ Fintype.card ι) :
    (univ.filter (fun T : Finset ι => T.card ≤ r)).card * (3 ^ r * 5 ^ (Fintype.card ι - r)) ≤
      8 ^ Fintype.card ι := by
  have key : ∀ T : Finset ι, T.card ≤ r →
      3 ^ r * 5 ^ (Fintype.card ι - r) ≤ 3 ^ T.card * 5 ^ (Fintype.card ι - T.card) := by
    intro T hT
    calc 3 ^ r * 5 ^ (Fintype.card ι - r)
        = 3 ^ T.card * (3 ^ (r - T.card) * 5 ^ (Fintype.card ι - r)) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hT]
      _ ≤ 3 ^ T.card * (5 ^ (r - T.card) * 5 ^ (Fintype.card ι - r)) := by
          gcongr
          norm_num
      _ = 3 ^ T.card * 5 ^ (Fintype.card ι - T.card) := by
          rw [← pow_add]
          congr 2
          omega
  calc (univ.filter (fun T : Finset ι => T.card ≤ r)).card * (3 ^ r * 5 ^ (Fintype.card ι - r))
      = ∑ _T ∈ univ.filter (fun T : Finset ι => T.card ≤ r),
          3 ^ r * 5 ^ (Fintype.card ι - r) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ T ∈ univ.filter (fun T : Finset ι => T.card ≤ r),
          3 ^ T.card * 5 ^ (Fintype.card ι - T.card) :=
        Finset.sum_le_sum fun T hT => key T (Finset.mem_filter.1 hT).2
    _ ≤ ∑ T : Finset ι, 3 ^ T.card * 5 ^ (Fintype.card ι - T.card) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 8 ^ Fintype.card ι :=
        (Fintype.sum_pow_mul_eq_add_pow ι (3 : ℕ) 5).trans (by norm_num)

end SpencerSix

/- ## Numerical inequalities -/

namespace SpencerSix

/-- The square root of `4 + t` lies below its tangent line at `t = 0`. -/
theorem nm_sqrt_four_add_le (t : ℝ) (ht : 0 ≤ t) : Real.sqrt (4 + t) ≤ 2 + t / 4 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg t]

/-- The real-variable core of `potential_step`, with `a = √m`, `b = √m'` and
`t = log n - log m`. -/
theorem nm_potential_real (t a b : ℝ) (ht : 0 ≤ t) (hb : 0 < b) (hab : 2 * b ≤ a) :
    Real.sqrt (4 + t) * a + b * (47 / 10 + (t / 2 + (Real.log a - Real.log b))) ≤
      a * (47 / 10 + t / 2) := by
  have ha : 0 < a := by linarith
  have h1 : Real.sqrt (4 + t) * a ≤ (2 + t / 4) * a :=
    mul_le_mul_of_nonneg_right (nm_sqrt_four_add_le t ht) ha.le
  have h2 : Real.log a - Real.log b ≤ Real.log 2 + a / (2 * b) - 1 := by
    have h3 : Real.log (a / (2 * b)) ≤ a / (2 * b) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div ha.ne' (by positivity), Real.log_mul (by norm_num) hb.ne'] at h3
    linarith
  have hl2 : Real.log 2 ≤ 7 / 10 := by
    have h := Real.log_two_lt_d9
    norm_num at h
    linarith
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : b * (a / (2 * b)) = a / 2 := by
    field_simp
  have h5 : b * (47 / 10 + (t / 2 + (Real.log a - Real.log b))) ≤
      b * (47 / 10 + (t / 2 + (Real.log 2 + a / (2 * b) - 1))) :=
    mul_le_mul_of_nonneg_left (by linarith) hb.le
  have h6 : b * (47 / 10 + t / 2 + Real.log 2 - 1) ≤
      a / 2 * (47 / 10 + t / 2 + Real.log 2 - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h7 : 0 ≤ a * (7 / 10 - Real.log 2) := mul_nonneg ha.le (by linarith)
  linarith

/-- One step of the potential function argument. -/
theorem potential_step (n m m' : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (hm' : 4 * m' ≤ m) :
    Real.sqrt (4 + Real.log n - Real.log m) * Real.sqrt m +
        Real.sqrt m' * (47 / 10 + (Real.log n - Real.log m') / 2) ≤
      Real.sqrt m * (47 / 10 + (Real.log n - Real.log m) / 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have ht : 0 ≤ Real.log n - Real.log m := sub_nonneg.2 (Real.log_le_log hm0 hmn')
  have ha : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have e1 : 4 + Real.log n - Real.log m = 4 + (Real.log n - Real.log m) := by ring
  rw [e1]
  rcases Nat.eq_zero_or_pos m' with rfl | hpos
  · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, add_zero]
    have h1 := mul_le_mul_of_nonneg_right (nm_sqrt_four_add_le _ ht) ha.le
    have h2 := mul_nonneg ha.le ht
    linarith
  · have hb0 : (0 : ℝ) < m' := by exact_mod_cast hpos
    have hb : 0 < Real.sqrt m' := Real.sqrt_pos.2 hb0
    have hab : 2 * Real.sqrt m' ≤ Real.sqrt m := by
      have h4 : (4 : ℝ) * m' ≤ m := by exact_mod_cast hm'
      have h5 : Real.sqrt (4 * m') = 2 * Real.sqrt m' := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [← h5]
      exact Real.sqrt_le_sqrt h4
    have key :=
      nm_potential_real (Real.log n - Real.log m) (Real.sqrt m) (Real.sqrt m') ht hb hab
    rw [Real.log_sqrt hm0.le, Real.log_sqrt hb0.le] at key
    have e2 : (Real.log n - Real.log m') / 2 =
        (Real.log n - Real.log m) / 2 + (Real.log m / 2 - Real.log m' / 2) := by ring
    rw [e2]
    exact key

/-- A crude lower bound for `exp 8`. -/
theorem nm_exp_eight_gt : (2560 : ℝ) < Real.exp 8 := by
  have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    norm_num at h
    linarith
  have h2 : Real.exp 1 ^ 8 = Real.exp 8 := by
    rw [Real.exp_one_pow]
    norm_num
  rw [← h2]
  calc (2560 : ℝ) < (27 / 10 : ℝ) ^ 8 := by norm_num
    _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8

/-- The real-variable core of `budget`, with `N = M * exp t`. -/
theorem nm_budget_real (M t : ℝ) (hM : 1024 ≤ M) (ht : 0 ≤ t) :
    Real.log (M + 1) + 2 * (M * Real.exp t) *
        (-Real.log (1 - Real.exp (-(8 + 2 * t))) + (8 + 2 * t) * Real.exp (-(8 + 2 * t))) <
      M / 32 := by
  have hM0 : 0 < M := by linarith
  have hg0 : 0 < Real.exp (-(8 + 2 * t)) := Real.exp_pos _
  have h8 : Real.exp (-8) < 1 / 2560 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) nm_exp_eight_gt
  have hgle : Real.exp (-(8 + 2 * t)) ≤ Real.exp (-8) := Real.exp_le_exp.2 (by linarith)
  have hprod : Real.exp t * Real.exp (-(8 + 2 * t)) = Real.exp (-8) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexpt : Real.exp (-t) * (1 + t) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
    have h2 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  generalize Real.exp (-(8 + 2 * t)) = g at hg0 hgle hprod ⊢
  have hgh : g ≤ 1 / 2 := by linarith
  have hlog : -Real.log (1 - g) ≤ 2 * g := by
    have h1 : 0 < 1 - g := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have h3 : (1 - g)⁻¹ ≤ 1 + 2 * g := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith [mul_nonneg hg0.le (sub_nonneg.2 hgh)]
    linarith
  have hbr : -Real.log (1 - g) + (8 + 2 * t) * g ≤ g * (10 + 2 * t) := by linarith
  have hstep1 : 2 * (M * Real.exp t) * (-Real.log (1 - g) + (8 + 2 * t) * g) ≤
      2 * (M * Real.exp t) * (g * (10 + 2 * t)) :=
    mul_le_mul_of_nonneg_left hbr (by positivity)
  have hstep2 : 2 * (M * Real.exp t) * (g * (10 + 2 * t)) =
      2 * M * Real.exp (-8) * (Real.exp (-t) * (10 + 2 * t)) := by
    calc 2 * (M * Real.exp t) * (g * (10 + 2 * t))
        = 2 * M * (Real.exp t * g) * (10 + 2 * t) := by ring
      _ = 2 * M * (Real.exp (-8) * Real.exp (-t)) * (10 + 2 * t) := by rw [hprod]
      _ = 2 * M * Real.exp (-8) * (Real.exp (-t) * (10 + 2 * t)) := by ring
  have hstep3 : Real.exp (-t) * (10 + 2 * t) ≤ 10 := by
    linarith [mul_nonneg (Real.exp_pos (-t)).le ht]
  have hstep4 : 2 * M * Real.exp (-8) * (Real.exp (-t) * (10 + 2 * t)) ≤
      2 * M * Real.exp (-8) * 10 :=
    mul_le_mul_of_nonneg_left hstep3 (by positivity)
  have hstep5 : 2 * M * Real.exp (-8) * 10 < M / 128 := by
    linarith [mul_lt_mul_of_pos_left h8 hM0]
  have hlogM : Real.log (M + 1) < 3 * M / 128 := by
    have h1 : Real.log ((M + 1) / 1024) ≤ (M + 1) / 1024 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
      norm_num
    rw [Real.log_div (by positivity) (by norm_num), h2] at h1
    have h3 := Real.log_two_lt_d9
    norm_num at h3
    linarith
  linarith

/-- The entropy budget of one round. -/
theorem budget (m N : ℕ) (hm : 1024 ≤ m) (hN : m ≤ N) :
    Real.log ((m : ℝ) + 1) +
        2 * (N : ℝ) * (-Real.log (1 - Real.exp (-(8 + 2 * (Real.log N - Real.log m)))) +
          (8 + 2 * (Real.log N - Real.log m)) *
            Real.exp (-(8 + 2 * (Real.log N - Real.log m)))) <
      (m : ℝ) / 32 := by
  have hm1 : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le hm0 hmN
  have ht : 0 ≤ Real.log N - Real.log m := sub_nonneg.2 (Real.log_le_log hm0 hmN)
  have hexp : (m : ℝ) * Real.exp (Real.log N - Real.log m) = N := by
    rw [Real.exp_sub, Real.exp_log hN0, Real.exp_log hm0]
    field_simp
  have key := nm_budget_real m (Real.log N - Real.log m) hm1 ht
  rw [hexp] at key
  exact key

/-- The numerical constant behind `log_le_of_mul_le`: it says that
`exp (1 / 4) ≤ 5 ^ 5 * 3 ^ 3 / 2 ^ 16`. -/
theorem nm_log_const : 16 * Real.log 2 + 1 / 4 ≤ 5 * Real.log 5 + 3 * Real.log 3 := by
  have h2 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp (1 / 4) ^ 4 < (84375 / 65536 : ℝ) ^ 4 := by
    rw [h2]
    calc Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      _ < (84375 / 65536 : ℝ) ^ 4 := by norm_num
  have h1 : Real.exp (1 / 4) ≤ 84375 / 65536 :=
    (lt_of_pow_lt_pow_left₀ 4 (by norm_num) h3).le
  have h4 : (1 : ℝ) / 4 ≤ Real.log (84375 / 65536) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact h1
  have h5 : Real.log (84375 / 65536) = 5 * Real.log 5 + 3 * Real.log 3 - 16 * Real.log 2 := by
    rw [show (84375 : ℝ) / 65536 = 5 ^ 5 * 3 ^ 3 / 2 ^ 16 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  linarith

/-- The entropy bound for the number of small subsets, in logarithmic form. -/
theorem log_le_of_mul_le (m r K : ℕ) (hK : 1 ≤ K) (hr : 8 * r ≤ 3 * m)
    (h : K * (3 ^ r * 5 ^ (m - r)) ≤ 8 ^ m) :
    Real.log K ≤ m * Real.log 2 - m / 32 := by
  have hrm : r ≤ m := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : (K : ℝ) * (3 ^ r * 5 ^ (m - r)) ≤ 8 ^ m := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hc
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_mul hK0.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub hrm, h8] at hlog
  have hr' : (8 : ℝ) * r ≤ 3 * m := by exact_mod_cast hr
  have h53 : 0 ≤ Real.log 5 - Real.log 3 :=
    sub_nonneg.2 (Real.log_le_log (by norm_num) (by norm_num))
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith [mul_le_mul_of_nonneg_right hr' h53, mul_le_mul_of_nonneg_left nm_log_const hm0]

end SpencerSix

/- ## Signed sums, buckets and the code of a colouring -/

namespace SpencerSix

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed sum of a colouring against the `±1` indicator of a set. -/
noncomputable def zsum (T : Finset ι) (ω : ι → Bool) : ℝ :=
  ∑ j, (if j ∈ T then (1 : ℝ) else -1) * sgn (ω j)

/-- The bucket of a signed sum, for buckets of width `2 * θ` centred at the multiples of
`2 * θ`. -/
noncomputable def bucket (θ : ℝ) (T : Finset ι) (ω : ι → Bool) : ℤ :=
  ⌊zsum T ω / (2 * θ) + 1 / 2⌋

/-- The code of a colouring: its weight together with the positive and the negative parts of
all buckets. -/
noncomputable def code {κ : Type*} (θ : ℝ) (T : κ → Finset ι) (ω : ι → Bool) :
    Option (κ × Bool) → ℕ :=
  fun p => p.elim (wt ω)
    (fun q => if q.2 then (bucket θ (T q.1) ω).toNat else (-(bucket θ (T q.1) ω)).toNat)

theorem mgf_zsum (T : Finset ι) (l : ℝ) :
    ∑ ω : ι → Bool, Real.exp (l * zsum T ω) ≤
      2 ^ Fintype.card ι * Real.exp (Fintype.card ι * l ^ 2 / 2) :=
  mgf_le (fun j => if j ∈ T then (1 : ℝ) else -1) (fun j => by split_ifs <;> simp) l

/-- The sum over a set of the difference of two colourings of equal weight is half the
difference of the signed sums. -/
theorem sum_sub_eq (T : Finset ι) (x y : ι → Bool) (h : wt x = wt y) :
    ∑ j ∈ T, (sgn (x j) - sgn (y j)) = (zsum T x - zsum T y) / 2 := by
  have h1 : ∑ j ∈ T, (sgn (x j) - sgn (y j)) =
      ∑ j, (if j ∈ T then sgn (x j) - sgn (y j) else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∀ j, (if j ∈ T then sgn (x j) - sgn (y j) else 0) =
      ((if j ∈ T then (1 : ℝ) else -1) * sgn (x j) - (if j ∈ T then (1 : ℝ) else -1) * sgn (y j)) / 2
        + (sgn (x j) - sgn (y j)) / 2 := by
    intro j; split_ifs <;> ring
  rw [h1, Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_sgn, sum_sgn, h]
  simp [zsum]

/-- Colourings in the same bucket have close signed sums. -/
theorem abs_zsum_sub_lt {θ : ℝ} (hθ : 0 < θ) {T : Finset ι} {x y : ι → Bool}
    (h : bucket θ T x = bucket θ T y) : |zsum T x - zsum T y| < 2 * θ := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  have h2 : zsum T x / (2 * θ) + 1 / 2 - (zsum T y / (2 * θ) + 1 / 2) =
      (zsum T x - zsum T y) / (2 * θ) := by ring
  rw [h2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * θ), div_lt_one (by positivity)] at h1
  exact h1

/-- An integer below `z / (2θ) + 1/2` which is nonpositive when `z < θ` has positive part at most
`exp (lam * (z - θ))`. -/
theorem toNat_le_exp {θ lam z : ℝ} {c : ℤ} (hθ : 0 < θ) (hl : 1 / (2 * θ) ≤ lam)
    (h1 : (c : ℝ) ≤ z / (2 * θ) + 1 / 2) (h2 : z < θ → c ≤ 0) :
    (c.toNat : ℝ) ≤ Real.exp (lam * (z - θ)) := by
  rcases le_or_gt c 0 with hc | hc
  · rw [Int.toNat_eq_zero.mpr hc]
    simpa using (Real.exp_pos _).le
  · have hz : θ ≤ z := by
      by_contra hz
      exact absurd (h2 (not_le.mp hz)) (not_le.mpr hc)
    have hcast : (c.toNat : ℝ) = (c : ℝ) := by
      have := Int.toNat_of_nonneg hc.le
      exact_mod_cast this
    have h3 : z / (2 * θ) + 1 / 2 = 1 / (2 * θ) * (z - θ) + 1 := by
      field_simp; ring
    have h4 : 1 / (2 * θ) * (z - θ) ≤ lam * (z - θ) :=
      mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hz)
    have h5 := Real.add_one_le_exp (lam * (z - θ))
    rw [hcast]
    linarith

theorem bucket_toNat_le {θ lam : ℝ} (hθ : 0 < θ) (hl : 1 / (2 * θ) ≤ lam) (T : Finset ι)
    (ω : ι → Bool) :
    ((bucket θ T ω).toNat : ℝ) ≤ Real.exp (lam * (zsum T ω - θ)) := by
  refine toNat_le_exp hθ hl (Int.floor_le _) (fun hz => ?_)
  have h1 : zsum T ω / (2 * θ) + 1 / 2 < 1 := by
    have : zsum T ω / (2 * θ) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have h2 : bucket θ T ω < 1 := Int.floor_lt.mpr (by exact_mod_cast h1)
  omega

theorem bucket_neg_toNat_le {θ lam : ℝ} (hθ : 0 < θ) (hl : 1 / (2 * θ) ≤ lam) (T : Finset ι)
    (ω : ι → Bool) :
    ((-(bucket θ T ω)).toNat : ℝ) ≤ Real.exp (lam * (-(zsum T ω) - θ)) := by
  refine toNat_le_exp hθ hl ?_ (fun hz => ?_)
  · have h1 := Int.lt_floor_add_one (zsum T ω / (2 * θ) + 1 / 2)
    have h2 : (-(zsum T ω)) / (2 * θ) = -(zsum T ω / (2 * θ)) := by ring
    rw [h2]
    push_cast
    change -((bucket θ T ω : ℤ) : ℝ) ≤ _
    unfold bucket
    linarith
  · have h1 : 0 ≤ zsum T ω / (2 * θ) + 1 / 2 := by
      have : -(1 / 2) ≤ zsum T ω / (2 * θ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have h2 : 0 ≤ bucket θ T ω := Int.floor_nonneg.mpr h1
    omega

/-- The expected positive (or negative) part of a bucket is controlled by the moment generating
function. -/
theorem sum_code_le {κ : Type*} {θ lam : ℝ} (hθ : 0 < θ) (hl : 1 / (2 * θ) ≤ lam)
    (T : κ → Finset ι) (q : κ × Bool) :
    ∑ ω : ι → Bool, (code θ T ω (some q) : ℝ) ≤
      2 ^ Fintype.card ι * Real.exp (Fintype.card ι * lam ^ 2 / 2 - lam * θ) := by
  obtain ⟨i, s⟩ := q
  cases s with
  | true =>
    have hle : ∀ ω : ι → Bool, (code θ T ω (some (i, true)) : ℝ) ≤
        Real.exp (-(lam * θ)) * Real.exp (lam * zsum (T i) ω) := by
      intro ω
      have h := bucket_toNat_le hθ hl (T i) ω
      rw [← Real.exp_add]
      have e : -(lam * θ) + lam * zsum (T i) ω = lam * (zsum (T i) ω - θ) := by ring
      rw [e]
      simpa [code] using h
    calc ∑ ω : ι → Bool, (code θ T ω (some (i, true)) : ℝ)
        ≤ ∑ ω : ι → Bool, Real.exp (-(lam * θ)) * Real.exp (lam * zsum (T i) ω) :=
          Finset.sum_le_sum (fun ω _ => hle ω)
      _ = Real.exp (-(lam * θ)) * ∑ ω : ι → Bool, Real.exp (lam * zsum (T i) ω) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp (-(lam * θ)) *
            (2 ^ Fintype.card ι * Real.exp (Fintype.card ι * lam ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (mgf_zsum (T i) lam) (Real.exp_pos _).le
      _ = 2 ^ Fintype.card ι * Real.exp (Fintype.card ι * lam ^ 2 / 2 - lam * θ) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  | false =>
    have hle : ∀ ω : ι → Bool, (code θ T ω (some (i, false)) : ℝ) ≤
        Real.exp (-(lam * θ)) * Real.exp (-lam * zsum (T i) ω) := by
      intro ω
      have h := bucket_neg_toNat_le hθ hl (T i) ω
      rw [← Real.exp_add]
      have e : -(lam * θ) + -lam * zsum (T i) ω = lam * (-(zsum (T i) ω) - θ) := by ring
      rw [e]
      simpa [code] using h
    calc ∑ ω : ι → Bool, (code θ T ω (some (i, false)) : ℝ)
        ≤ ∑ ω : ι → Bool, Real.exp (-(lam * θ)) * Real.exp (-lam * zsum (T i) ω) :=
          Finset.sum_le_sum (fun ω _ => hle ω)
      _ = Real.exp (-(lam * θ)) * ∑ ω : ι → Bool, Real.exp (-lam * zsum (T i) ω) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp (-(lam * θ)) *
            (2 ^ Fintype.card ι * Real.exp (Fintype.card ι * (-lam) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (mgf_zsum (T i) (-lam)) (Real.exp_pos _).le
      _ = 2 ^ Fintype.card ι * Real.exp (Fintype.card ι * lam ^ 2 / 2 - lam * θ) := by
          rw [sub_eq_add_neg, Real.exp_add, neg_sq]; ring

/-- A geometric weight is a sub-probability on any finite set of naturals. -/
theorem geom_sum_le_one {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s : Finset ℕ) :
    ∑ k ∈ s, (1 - γ) * γ ^ k ≤ 1 := by
  calc ∑ k ∈ s, (1 - γ) * γ ^ k
      ≤ ∑ k ∈ range (s.sup id).succ, (1 - γ) * γ ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_range_sup_succ s)
          (fun k _ _ => mul_nonneg (by linarith) (pow_nonneg h0 k))
    _ = 1 - γ ^ (s.sup id).succ := by rw [← Finset.mul_sum, mul_neg_geom_sum]
    _ ≤ 1 := by linarith [pow_nonneg h0 (s.sup id).succ]

end SpencerSix

/- ## The partial colouring lemma -/

namespace SpencerSix

open Finset

/-- The entropy method: some fibre of the code is large. -/
theorem exists_large_fiber {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hm : 1024 ≤ Fintype.card ι) (hN : Fintype.card ι ≤ Fintype.card κ) (T : κ → Finset ι) :
    ∃ ω₀ : ι → Bool, (Fintype.card ι : ℝ) * Real.log 2 - Fintype.card ι / 32 <
      Real.log ((univ.filter (fun ω : ι → Bool =>
        code (2 * (Real.sqrt (4 + Real.log (Fintype.card κ) - Real.log (Fintype.card ι)) *
          Real.sqrt (Fintype.card ι))) T ω =
        code (2 * (Real.sqrt (4 + Real.log (Fintype.card κ) - Real.log (Fintype.card ι)) *
          Real.sqrt (Fintype.card ι))) T ω₀)).card) := by
  set m := Fintype.card ι with hm_def
  set N := Fintype.card κ with hN_def
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hN
  have ht0 : 0 ≤ Real.log N - Real.log m := sub_nonneg.mpr (Real.log_le_log hm0 hmN)
  set L : ℝ := Real.sqrt (4 + Real.log N - Real.log m) with hL
  set t : ℝ := Real.log N - Real.log m with ht
  have hL2 : L ^ 2 = 4 + t := by
    rw [hL, Real.sq_sqrt (by linarith)]; ring
  have hLpos : 0 < L := Real.sqrt_pos.mpr (by linarith)
  have hsm : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  have hsmpos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  set θ : ℝ := 2 * (L * Real.sqrt m) with hθ
  have hθpos : 0 < θ := by positivity
  have hθ2 : θ ^ 2 = 4 * (4 + t) * m := by
    rw [hθ, mul_pow, mul_pow, hL2, hsm]; ring
  set lam : ℝ := θ / m with hlam
  have hlam1 : 1 / (2 * θ) ≤ lam := by
    rw [hlam, div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  set x : ℝ := 8 + 2 * t with hx
  have hxpos : 0 < x := by linarith
  set γ : ℝ := Real.exp (-x) with hγ
  have hγpos : 0 < γ := Real.exp_pos _
  have hγlt : γ < 1 := by
    rw [hγ]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hexpo : (m : ℝ) * lam ^ 2 / 2 - lam * θ = -x := by
    have h1 : (m : ℝ) * lam ^ 2 / 2 - lam * θ = -(θ ^ 2) / (2 * m) := by
      rw [hlam]; field_simp; ring
    rw [h1, hθ2, hx]; field_simp; ring
  set f : Option (κ × Bool) → ℕ → ℝ :=
    fun p k => p.elim (1 / ((m : ℝ) + 1)) (fun _ => (1 - γ) * γ ^ k) with hf
  have hfpos : ∀ p k, 0 < f p k := by
    intro p k
    cases p with
    | none => simp only [hf, Option.elim]; positivity
    | some q => simp only [hf, Option.elim]; exact mul_pos (by linarith) (pow_pos hγpos k)
  have hfsum : ∀ p, ∑ k ∈ univ.image (fun ω : ι → Bool => code θ T ω p), f p k ≤ 1 := by
    intro p
    cases p with
    | none =>
      simp only [hf, Option.elim, Finset.sum_const, nsmul_eq_mul]
      have hc : (univ.image (fun ω : ι → Bool => code θ T ω none)).card ≤ m + 1 := by
        calc (univ.image (fun ω : ι → Bool => code θ T ω none)).card
            ≤ (range (m + 1)).card := Finset.card_le_card (by
              intro k hk
              obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le ω)))
          _ = m + 1 := Finset.card_range _
      rw [mul_one_div, div_le_one (by positivity)]
      exact_mod_cast hc
    | some q => simp only [hf, Option.elim]; exact geom_sum_le_one hγpos.le hγlt _
  obtain ⟨ω₀, hω₀⟩ := gibbs (code θ T) f hfpos hfsum
  refine ⟨ω₀, ?_⟩
  set F := univ.filter (fun ω : ι → Bool => code θ T ω = code θ T ω₀) with hF
  have hFpos : (0 : ℝ) < F.card := by
    have : 0 < F.card := Finset.card_pos.mpr ⟨ω₀, by simp [hF]⟩
    exact_mod_cast this
  have hcardΩ : Fintype.card (ι → Bool) = 2 ^ m := by simp [hm_def]
  have hcardq : ((univ : Finset (κ × Bool)).card : ℝ) = 2 * N := by
    simp [hN_def]; ring
  have hpt : ∀ ω : ι → Bool, ∑ p, Real.log (f p (code θ T ω p)) =
      -Real.log ((m : ℝ) + 1) + 2 * N * Real.log (1 - γ) -
        x * ∑ q : κ × Bool, (code θ T ω (some q) : ℝ) := by
    intro ω
    rw [Fintype.sum_option]
    have h1 : Real.log (f none (code θ T ω none)) = -Real.log ((m : ℝ) + 1) := by
      simp only [hf, Option.elim]; rw [one_div, Real.log_inv]
    have h2 : ∀ q : κ × Bool, Real.log (f (some q) (code θ T ω (some q))) =
        Real.log (1 - γ) - x * (code θ T ω (some q) : ℝ) := by
      intro q
      simp only [hf, Option.elim]
      rw [Real.log_mul (by linarith) (pow_ne_zero _ hγpos.ne'), Real.log_pow, hγ, Real.log_exp]
      ring
    rw [h1, Finset.sum_congr rfl (fun q _ => h2 q), Finset.sum_sub_distrib, Finset.sum_const,
      ← Finset.mul_sum, nsmul_eq_mul, hcardq]
    ring
  have hcost : ∀ q : κ × Bool, ∑ ω : ι → Bool, (code θ T ω (some q) : ℝ) ≤ 2 ^ m * γ := by
    intro q
    have h := sum_code_le hθpos hlam1 T q
    rw [hexpo] at h
    exact h
  have hsumbound : ∑ ω : ι → Bool, ∑ q : κ × Bool, (code θ T ω (some q) : ℝ) ≤
      2 * N * (2 ^ m * γ) := by
    rw [Finset.sum_comm]
    calc ∑ q : κ × Bool, ∑ ω : ι → Bool, (code θ T ω (some q) : ℝ)
        ≤ ∑ _q : κ × Bool, (2 : ℝ) ^ m * γ := Finset.sum_le_sum (fun q _ => hcost q)
      _ = 2 * N * (2 ^ m * γ) := by rw [Finset.sum_const, nsmul_eq_mul, hcardq]
  have hbudget := budget m N hm hN
  rw [← ht, ← hx, ← hγ] at hbudget
  have hlhs : ∑ ω : ι → Bool, ∑ p, Real.log (f p (code θ T ω p)) =
      2 ^ m * (-Real.log ((m : ℝ) + 1) + 2 * N * Real.log (1 - γ)) -
        x * ∑ ω : ι → Bool, ∑ q : κ × Bool, (code θ T ω (some q) : ℝ) := by
    rw [Finset.sum_congr rfl (fun ω _ => hpt ω), Finset.sum_sub_distrib, Finset.sum_const,
      ← Finset.mul_sum, Finset.card_univ, hcardΩ, nsmul_eq_mul]
    push_cast
    ring
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hlogdiv : Real.log ((F.card : ℝ) / ((2 ^ m : ℕ) : ℝ)) =
      Real.log F.card - m * Real.log 2 := by
    rw [Real.log_div hFpos.ne' (by positivity)]
    push_cast
    rw [Real.log_pow]
  rw [hlhs, hcardΩ, hlogdiv] at hω₀
  push_cast at hω₀
  have h3 : (2 : ℝ) ^ m * (-Real.log ((m : ℝ) + 1) + 2 * N * Real.log (1 - γ) - 2 * N * x * γ) ≤
      2 ^ m * (Real.log F.card - m * Real.log 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hsumbound hxpos.le]
  have h4 := le_of_mul_le_mul_left h3 h2m
  linarith

/-- **Partial colouring lemma.** Given `N ≥ m` sets on `m ≥ 1024` points, there are two
colourings which differ on more than three quarters of the points and whose difference has
small sum on every set. -/
theorem partial_coloring {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hm : 1024 ≤ Fintype.card ι) (hN : Fintype.card ι ≤ Fintype.card κ) (T : κ → Finset ι) :
    ∃ ω ω' : ι → Bool,
      4 * (univ.filter (fun j => ω j = ω' j)).card < Fintype.card ι ∧
      ∀ i, |∑ j ∈ T i, (sgn (ω j) - sgn (ω' j))| ≤
        2 * (Real.sqrt (4 + Real.log (Fintype.card κ) - Real.log (Fintype.card ι)) *
          Real.sqrt (Fintype.card ι)) := by
  obtain ⟨ω₀, hbig⟩ := exists_large_fiber hm hN T
  set m := Fintype.card ι with hm_def
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have ht0 : 0 ≤ Real.log (Fintype.card κ) - Real.log m :=
    sub_nonneg.mpr (Real.log_le_log hm0 (by exact_mod_cast hN))
  set θ : ℝ := 2 * (Real.sqrt (4 + Real.log (Fintype.card κ) - Real.log m) * Real.sqrt m) with hθ
  have hθpos : 0 < θ := by
    have h1 : 0 < Real.sqrt (4 + Real.log (Fintype.card κ) - Real.log m) :=
      Real.sqrt_pos.mpr (by linarith)
    have h2 : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
    positivity
  set F := univ.filter (fun ω : ι → Bool => code θ T ω = code θ T ω₀) with hF
  set r := 3 * m / 8 with hr
  set D : Finset ℝ := (range r).image (fun k : ℕ => (m : ℝ) - 4 * ((k : ℝ) + 1)) with hD
  have hDcard : D.card ≤ r := Finset.card_image_le.trans (by simp)
  have hDm : (m : ℝ) ∉ D := by
    simp only [hD, Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro k _ hk
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hFlarge : (univ.filter (fun S : Finset ι => S.card ≤ r)).card < F.card := by
    by_contra hle
    rw [not_lt] at hle
    have h8 := card_small_sets (ι := ι) r (by omega)
    have h9 : F.card * (3 ^ r * 5 ^ (m - r)) ≤ 8 ^ m := (Nat.mul_le_mul_right _ hle).trans h8
    have hFpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨ω₀, by simp [hF]⟩
    have := log_le_of_mul_le m r F.card hFpos (by omega) h9
    linarith
  have hex : ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ ∑ j, sgn (x j) * sgn (y j) ∉ D := by
    by_contra hno
    have hall : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∑ j, sgn (x j) * sgn (y j) ∈ D := by
      intro x hx y hy hxy
      by_contra hmem
      exact hno ⟨x, hx, y, hy, hxy, hmem⟩
    have h1 := card_le_of_inner_mem F D hDm hall
    have h2 : (univ.filter (fun S : Finset ι => S.card ≤ D.card)).card ≤
        (univ.filter (fun S : Finset ι => S.card ≤ r)).card :=
      Finset.card_le_card (fun S hS => by
        rw [Finset.mem_filter] at hS ⊢
        exact ⟨hS.1, hS.2.trans hDcard⟩)
    omega
  obtain ⟨x, hx, y, hy, hxy, hnot⟩ := hex
  have hcode : code θ T x = code θ T y :=
    ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm
  have hwt : wt x = wt y := congrFun hcode none
  have hbk : ∀ i, bucket θ (T i) x = bucket θ (T i) y := by
    intro i
    have h1 : (bucket θ (T i) x).toNat = (bucket θ (T i) y).toNat := by
      simpa [code] using congrFun hcode (some (i, true))
    have h2 : (-(bucket θ (T i) x)).toNat = (-(bucket θ (T i) y)).toNat := by
      simpa [code] using congrFun hcode (some (i, false))
    have e1 := Int.toNat_sub_toNat_neg (bucket θ (T i) x)
    have e2 := Int.toNat_sub_toNat_neg (bucket θ (T i) y)
    rw [← e1, ← e2, h1, h2]
  refine ⟨x, y, ?_, ?_⟩
  · set k := (univ.filter (fun j => x j = true ∧ y j = false)).card with hk
    set z := (univ.filter (fun j => x j = y j)).card with hz
    have e1 := inner_eq_agree x y
    have e2 := inner_eq_of_wt_eq x y hwt
    have hzlt : z < m := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
      calc z < (univ : Finset ι).card :=
            Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, mem_univ j, hj⟩)
        _ = m := Finset.card_univ
    have hzk : (z : ℝ) + 2 * k = m := by linarith
    have hzk' : z + 2 * k = m := by exact_mod_cast hzk
    have hk1 : 1 ≤ k := by omega
    have hkr : r < k := by
      by_contra hkr
      rw [not_lt] at hkr
      apply hnot
      rw [e2, hD, Finset.mem_image]
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1]; simp
      rw [this]; ring
    omega
  · intro i
    rw [sum_sub_eq (T i) x y hwt, abs_div, abs_two]
    have := abs_zsum_sub_lt hθpos (hbk i)
    linarith

end SpencerSix

/- ## The case of few sets (a random colouring works) -/

namespace SpencerSix

open Finset

/-- For `n ≤ 2 ^ 20` a colouring minimising the exponential potential has discrepancy at most
`6 * √n` (Hoeffding's bound together with the union bound). -/
theorem small_case (n : ℕ) (hn : n ≤ 2 ^ 20) (S : Fin n → Finset (Fin n)) :
    ∃ χ : Fin n → ℝ, (∀ j, χ j = 1 ∨ χ j = -1) ∧
      ∀ i, |∑ j ∈ S i, χ j| ≤ 6 * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exact ⟨fun _ => 1, fun _ => Or.inl rfl, fun i => i.elim0⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  set l : ℝ := 6 / Real.sqrt n with hl
  have hl2 : (n : ℝ) * l ^ 2 / 2 = 18 := by
    rw [hl, div_pow, hss]; field_simp; norm_num
  have hZ : ∀ (i : Fin n) (ω : Fin n → Bool), ∑ j ∈ S i, sgn (ω j) =
      ∑ j, (if j ∈ S i then (1 : ℝ) else 0) * sgn (ω j) := by
    intro i ω
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hmgf : ∀ (i : Fin n) (s : ℝ), s ^ 2 = l ^ 2 →
      ∑ ω : Fin n → Bool, Real.exp (s * ∑ j ∈ S i, sgn (ω j)) ≤ 2 ^ n * Real.exp 18 := by
    intro i s hs2
    have h := mgf_le (fun j => if j ∈ S i then (1 : ℝ) else 0)
      (fun j => by split_ifs <;> simp) s
    rw [Fintype.card_fin, hs2, hl2] at h
    simpa only [hZ] using h
  have htot : ∑ ω : Fin n → Bool,
      ∑ i, (Real.exp (l * ∑ j ∈ S i, sgn (ω j)) + Real.exp (-l * ∑ j ∈ S i, sgn (ω j))) ≤
      ∑ _ω : Fin n → Bool, (2 * n * Real.exp 18) := by
    rw [Finset.sum_comm]
    calc ∑ i, ∑ ω : Fin n → Bool,
          (Real.exp (l * ∑ j ∈ S i, sgn (ω j)) + Real.exp (-l * ∑ j ∈ S i, sgn (ω j)))
        ≤ ∑ _i : Fin n, ((2 : ℝ) ^ n * Real.exp 18 + 2 ^ n * Real.exp 18) := by
          apply Finset.sum_le_sum
          intro i _
          rw [Finset.sum_add_distrib]
          exact add_le_add (hmgf i l rfl) (hmgf i (-l) (by ring))
      _ = ∑ _ω : Fin n → Bool, (2 * n * Real.exp 18) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
            Fintype.card_bool, Finset.prod_const, nsmul_eq_mul]
          push_cast
          ring
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htot
  refine ⟨fun j => sgn (ω j), fun j => sgn_eq_or (ω j), fun i => ?_⟩
  set z : ℝ := ∑ j ∈ S i, sgn (ω j) with hz
  have h1 : Real.exp (l * |z|) ≤ Real.exp (l * z) + Real.exp (-l * z) := by
    rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-l * z)]
    · rw [h, show l * -z = -l * z by ring]; linarith [Real.exp_pos (l * z)]
  have h2 : Real.exp (l * z) + Real.exp (-l * z) ≤
      ∑ i', (Real.exp (l * ∑ j ∈ S i', sgn (ω j)) + Real.exp (-l * ∑ j ∈ S i', sgn (ω j))) :=
    Finset.single_le_sum
      (f := fun i' => Real.exp (l * ∑ j ∈ S i', sgn (ω j)) + Real.exp (-l * ∑ j ∈ S i', sgn (ω j)))
      (fun i' _ => by positivity) (Finset.mem_univ i)
  have h3 : (2 : ℝ) * n ≤ Real.exp 18 := by
    have he : (9 / 4 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h18 : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
    have hn' : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hn
    calc (2 : ℝ) * n ≤ (9 / 4) ^ 18 := by norm_num; linarith
      _ ≤ Real.exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) he 18
      _ = Real.exp 18 := h18.symm
  have h4 : Real.exp (l * |z|) ≤ Real.exp 36 := by
    have h36 : Real.exp 36 = Real.exp 18 * Real.exp 18 := by rw [← Real.exp_add]; norm_num
    rw [h36]
    nlinarith [Real.exp_pos 18]
  have h5 : l * |z| ≤ 36 := Real.exp_le_exp.mp h4
  rw [hl, div_mul_eq_mul_div, div_le_iff₀ hs] at h5
  linarith

end SpencerSix

/- ## Iterating the partial colouring lemma -/

namespace SpencerSix

open Finset

/-- Iterated partial colouring: on `m ≤ n` points, with `n` sets, there is a full colouring
whose discrepancy is controlled by the potential `√m * (4.7 + log (n / m) / 2)`. -/
theorem coloring_aux (n : ℕ) : ∀ (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι],
    Fintype.card ι = m → m ≤ n → ∀ T : Fin n → Finset ι,
    ∃ χ : ι → ℝ, (∀ j, χ j = 1 ∨ χ j = -1) ∧
      ∀ i, |∑ j ∈ T i, χ j| ≤
        Real.sqrt m * (47 / 10 + (Real.log n - Real.log m) / 2) + 1024 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ι _ _ hcard hmn T
    rcases lt_or_ge m 1024 with hsmall | hbig
    · refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun i => ?_⟩
      have h1 : |∑ _j ∈ T i, (1 : ℝ)| ≤ 1024 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
        have h : (T i).card ≤ Fintype.card ι := Finset.card_le_univ _
        have h' : (T i).card ≤ 1024 := by omega
        exact_mod_cast h'
      have h2 : 0 ≤ Real.sqrt m * (47 / 10 + (Real.log n - Real.log m) / 2) := by
        apply mul_nonneg (Real.sqrt_nonneg _)
        have h3 : Real.log m ≤ Real.log n := by
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · subst h0
            simpa using Real.log_natCast_nonneg n
          · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hmn)
        linarith
      linarith
    · obtain ⟨ω, ω', hz, hdisc⟩ :=
        partial_coloring (ι := ι) (κ := Fin n) (by omega) (by rw [Fintype.card_fin]; omega) T
      rw [Fintype.card_fin, hcard] at hdisc
      rw [hcard] at hz
      have hm'eq : Fintype.card {j // ω j = ω' j} = (univ.filter (fun j => ω j = ω' j)).card :=
        Fintype.card_subtype _
      obtain ⟨χ', hχ', hb'⟩ := ih (Fintype.card {j // ω j = ω' j}) (by omega) {j // ω j = ω' j} rfl
        (by omega) (fun i => (T i).subtype (fun j => ω j = ω' j))
      refine ⟨fun j => if h : ω j = ω' j then χ' ⟨j, h⟩ else sgn (ω j), ?_, ?_⟩
      · intro j
        by_cases h : ω j = ω' j
        · simp only [dite_eq_left h]; exact hχ' _
        · simp only [dite_eq_right h]; exact sgn_eq_or _
      · intro i
        have e1 : ∑ j ∈ (T i).subtype (fun j => ω j = ω' j), χ' j =
            ∑ j ∈ T i, (if h : ω j = ω' j then χ' ⟨j, h⟩ else 0) := by
          calc ∑ j ∈ (T i).subtype (fun j => ω j = ω' j), χ' j
              = ∑ j ∈ (T i).subtype (fun j => ω j = ω' j),
                  (if h : ω (j : ι) = ω' (j : ι) then χ' ⟨(j : ι), h⟩ else 0) :=
                Finset.sum_congr rfl (fun j _ => by rw [dite_eq_left j.2])
            _ = ∑ a ∈ (T i).filter (fun j => ω j = ω' j),
                  (if h : ω a = ω' a then χ' ⟨a, h⟩ else 0) :=
                Finset.sum_subtype_eq_sum_filter
                  (fun a => if h : ω a = ω' a then χ' ⟨a, h⟩ else 0)
            _ = ∑ j ∈ T i, (if h : ω j = ω' j then χ' ⟨j, h⟩ else 0) := by
                rw [Finset.sum_filter]
                exact Finset.sum_congr rfl (fun a _ => by by_cases h : ω a = ω' a <;> simp [h])
        have hsplit : ∑ j ∈ T i, (if h : ω j = ω' j then χ' ⟨j, h⟩ else sgn (ω j)) =
            (∑ j ∈ T i, (sgn (ω j) - sgn (ω' j))) / 2 +
              ∑ j ∈ (T i).subtype (fun j => ω j = ω' j), χ' j := by
          rw [e1, Finset.sum_div, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : ω j = ω' j
          · have hs : sgn (ω j) = sgn (ω' j) := congrArg sgn h
            rw [dite_eq_left h, dite_eq_left h]
            linarith
          · have hs : sgn (ω' j) = -sgn (ω j) := by
              revert h
              cases ω j <;> cases ω' j <;> simp
            rw [dite_eq_right h, dite_eq_right h]
            linarith
        have hA := hdisc i
        have hB := hb' i
        have hpot := potential_step n m (Fintype.card {j // ω j = ω' j}) (by omega) hmn (by omega)
        rw [hsplit]
        calc |(∑ j ∈ T i, (sgn (ω j) - sgn (ω' j))) / 2 +
              ∑ j ∈ (T i).subtype (fun j => ω j = ω' j), χ' j|
            ≤ |(∑ j ∈ T i, (sgn (ω j) - sgn (ω' j))) / 2| +
              |∑ j ∈ (T i).subtype (fun j => ω j = ω' j), χ' j| := abs_add_le _ _
          _ ≤ Real.sqrt (4 + Real.log n - Real.log m) * Real.sqrt m +
              (Real.sqrt (Fintype.card {j // ω j = ω' j}) *
                (47 / 10 + (Real.log n - Real.log (Fintype.card {j // ω j = ω' j})) / 2) + 1024) := by
              rw [abs_div, abs_two]
              exact add_le_add (by linarith) hB
          _ ≤ Real.sqrt m * (47 / 10 + (Real.log n - Real.log m) / 2) + 1024 := by linarith

/-- **Spencer's theorem** with the constant `5.7 < 6`. -/
theorem six_deviations (n : ℕ) (S : Fin n → Finset (Fin n)) :
    ∃ χ : Fin n → ℝ, (∀ j, χ j = 1 ∨ χ j = -1) ∧
      ∀ i, |∑ j ∈ S i, χ j| ≤ 6 * Real.sqrt n := by
  rcases le_or_gt n (2 ^ 20) with h | h
  · exact small_case n h S
  · obtain ⟨χ, hχ, hb⟩ := coloring_aux n n (Fin n) (Fintype.card_fin n) le_rfl S
    refine ⟨χ, hχ, fun i => (hb i).trans ?_⟩
    have h1 : (1024 : ℝ) ≤ Real.sqrt n := by
      apply Real.le_sqrt_of_sq_le
      have h2 : (2 ^ 20 : ℕ) ≤ n := h.le
      have h3 : ((2 ^ 20 : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
      norm_num at h3 ⊢
      exact h3
    rw [sub_self, zero_div, add_zero]
    linarith

end SpencerSix
