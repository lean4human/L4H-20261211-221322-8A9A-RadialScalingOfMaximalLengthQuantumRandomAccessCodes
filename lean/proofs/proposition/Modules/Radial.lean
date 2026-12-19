import Mathlib

/- Liabøtrø, Phys. Rev. A 95, 052315 (2017), Sections VII, VIII and XI.
A qutrit example with dimension nine and forty settings. -/

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
noncomputable section

namespace Radial

-- Quadratic phases over the two-dimensional vector space over the field of order three.
def ω : ℂ := (-1/2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I

lemma ω_re : ω.re = -1/2 := by simp [ω, Complex.add_re, Complex.mul_re]
lemma ω_im : ω.im = Real.sqrt 3 / 2 := by simp [ω, Complex.add_im, Complex.mul_im]
lemma ω_cubic : ω^2 + ω + 1 = 0 := by
  apply Complex.ext
  · simp [Complex.add_re, pow_two, Complex.mul_re, ω_re, ω_im]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]
  · simp [Complex.add_im, pow_two, Complex.mul_im, ω_re, ω_im]
    ring
lemma ω_cube : ω^3 = 1 := by linear_combination (ω-1)*ω_cubic
lemma ω_star : star ω = ω^2 := by
  apply Complex.ext
  · simp [pow_two, Complex.mul_re, ω_re, ω_im]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]
  · simp [pow_two, Complex.mul_im, ω_re, ω_im]
    ring

abbrev F := ZMod 3

def digit0 (x : Fin 9) : F := (x.val / 3 : ℕ)
def digit1 (x : Fin 9) : F := (x.val % 3 : ℕ)

def exponent (b : Fin 10) (x k : Fin 9) : F :=
  let a : F := ((b.val-1)/3 : ℕ)
  let c : F := ((b.val-1)%3 : ℕ)
  a*(digit0 x^2-digit1 x^2) + 2*c*digit0 x*digit1 x +
    digit0 k*digit0 x+digit1 k*digit1 x

def phase (r : F) : ℂ := if r=0 then 1 else if r=1 then ω else ω^2

def mbasis (b : Fin 10) : Matrix (Fin 9) (Fin 9) ℂ := fun x k =>
  if b = 0 then if x = k then 1 else 0 else (1/3 : ℂ)*phase (exponent b x k)

def oa (r : Fin 4) (k : Fin 9) : Fin 3 :=
  ⟨(if r=0 then digit0 k else if r=1 then digit1 k else if r=2 then digit0 k+digit1 k else digit0 k-digit1 k).val,
   ZMod.val_lt _⟩

lemma oa_row (r : Fin 4) (j : Fin 3) :
    (∑ k : Fin 9, if oa r k = j then (1 : ℕ) else 0) = 3 := by decide +revert
lemma oa_pair (r s : Fin 4) (h : r≠s) (j l : Fin 3) :
    (∑ k : Fin 9, if oa r k = j ∧ oa s k = l then (1 : ℕ) else 0) = 1 := by decide +revert


lemma tri (r : F) : r = 0 ∨ r = 1 ∨ r = 2 := by decide +revert

lemma ph0 : phase 0 = 1 := by simp [phase]
lemma ph1 : phase 1 = ω := by simp [phase]
lemma ph2 : phase 2 = ω^2 := by
  rw [phase, ite_eq_right (by decide : (2:F) ≠ 0), ite_eq_right (by decide : (2:F) ≠ 1)]

lemma phase_sub (r s : F) : star (phase r) * phase s = phase (s-r) := by
  rcases tri r with rfl|rfl|rfl <;> rcases tri s with rfl|rfl|rfl
  all_goals simp only [show (0:F)-1 = 2 by decide, show (0:F)-2 = 1 by decide,
    show (1:F)-2 = 2 by decide, show (2:F)-1 = 1 by decide,
    sub_self, sub_zero, ph0, ph1, ph2, star_pow, star_one, ω_star, one_mul, mul_one]
  all_goals first | linear_combination ω_cube | linear_combination ω * ω_cube |
    linear_combination (ω^3+1) * ω_cube | linear_combination ω^2 * ω_cube

lemma phase_norm (r : F) : Complex.normSq (phase r) = 1 := by
  have h := phase_sub r r
  rw [sub_self, ph0] at h
  change (starRingEnd ℂ) (phase r) * phase r = 1 at h
  rw [mul_comm, Complex.mul_conj] at h
  exact_mod_cast h

def countExp (b c : Fin 10) (k l : Fin 9) (r : F) : ℕ :=
  ∑ x : Fin 9, if exponent c x l - exponent b x k = r then 1 else 0

lemma same_count (b : Fin 10) (k l : Fin 9) (h : k ≠ l) (r : F) :
    countExp b b k l r = 3 := by decide +revert

def qa (b : Fin 10) : F := ((b.val-1)/3 : ℕ)
def qb (b : Fin 10) : F := ((b.val-1)%3 : ℕ)

def quad (a b u v : F) (x : Fin 9) : F :=
  a*(digit0 x^2-digit1 x^2)+2*b*digit0 x*digit1 x+u*digit0 x+v*digit1 x

def quadCount (a b u v r : F) : ℕ := ∑ x : Fin 9, if quad a b u v x = r then 1 else 0

lemma exponent_diff (b c : Fin 10) (x k l : Fin 9) :
    exponent c x l - exponent b x k = quad (qa c-qa b) (qb c-qb b) (digit0 l-digit0 k) (digit1 l-digit1 k) x := by
  unfold exponent quad qa qb
  ring

lemma diff_quad_count (a b u v : F) (h : a ≠ 0 ∨ b ≠ 0) :
    (quadCount a b u v 0 = 5 ∧ quadCount a b u v 1 = 2 ∧ quadCount a b u v 2 = 2) ∨
    (quadCount a b u v 1 = 5 ∧ quadCount a b u v 0 = 2 ∧ quadCount a b u v 2 = 2) ∨
    (quadCount a b u v 2 = 5 ∧ quadCount a b u v 0 = 2 ∧ quadCount a b u v 1 = 2) ∨
    (quadCount a b u v 0 = 1 ∧ quadCount a b u v 1 = 4 ∧ quadCount a b u v 2 = 4) ∨
    (quadCount a b u v 1 = 1 ∧ quadCount a b u v 0 = 4 ∧ quadCount a b u v 2 = 4) ∨
    (quadCount a b u v 2 = 1 ∧ quadCount a b u v 0 = 4 ∧ quadCount a b u v 1 = 4) := by
  decide +revert

lemma diff_coeff (b c : Fin 10) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c) :
    qa c - qa b ≠ 0 ∨ qb c - qb b ≠ 0 := by decide +revert

lemma countExp_eq (b c : Fin 10) (k l : Fin 9) (r : F) :
    countExp b c k l r = quadCount (qa c-qa b) (qb c-qb b) (digit0 l-digit0 k) (digit1 l-digit1 k) r := by
  unfold countExp quadCount
  simp only [exponent_diff]

-- Use the phase counts to establish orthogonality and unbiasedness.
def overlap (b c : Fin 10) (k l : Fin 9) :=
  ∑ x, star (mbasis b x k) * mbasis c x l

lemma sum_phase (b c : Fin 10) (k l : Fin 9) :
    (∑ x, phase (exponent c x l - exponent b x k)) =
      (countExp b c k l 0 : ℂ) + (countExp b c k l 1 : ℂ)*ω +
        (countExp b c k l 2 : ℂ)*ω^2 := by
  unfold countExp
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases tri (exponent c x l - exponent b x k) with h|h|h <;>
    simp [h, ph0, ph1, ph2, show (2:F) ≠ 0 by decide, show (2:F) ≠ 1 by decide,
      show (0:F) ≠ 2 by decide, show (1:F) ≠ 2 by decide]

lemma overlap_nonzero {b c : Fin 10} (hb : b ≠ 0) (hc : c ≠ 0) (k l : Fin 9) :
    overlap b c k l = (1/9 : ℂ) * ∑ x, phase (exponent c x l - exponent b x k) := by
  rw [overlap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [mbasis, hb, hc, ite_false, star_mul, ← phase_sub]
  rw [show star (1/3 : ℂ) = 1/3 by simp]
  ring

lemma norm_scaled (r : F) :
    Complex.normSq ((1/3 : ℂ) * phase r) = 1/9 := by
  rw [map_mul, phase_norm]
  norm_num [Complex.normSq_apply]

lemma ortho (b : Fin 10) (k l : Fin 9) :
    overlap b b k l = if k = l then 1 else 0 := by
  by_cases hb : b = 0
  · subst b
    simp [overlap, mbasis, eq_comm]
  rw [overlap_nonzero hb hb]
  by_cases h : k = l
  · subst l
    simp [ph0]
  rw [ite_eq_right h, sum_phase, same_count _ _ _ h, same_count _ _ _ h, same_count _ _ _ h]
  push_cast
  linear_combination ω_cubic / 3

lemma quad_norm (a b u v : F) (h : a ≠ 0 ∨ b ≠ 0) :
    Complex.normSq ((1/9 : ℂ) * ((quadCount a b u v 0 : ℂ) +
      (quadCount a b u v 1 : ℂ) * ω + (quadCount a b u v 2 : ℂ) * ω^2)) = 1/9 := by
  have hneg (r : F) : Complex.normSq (-((1/3 : ℂ) * phase r)) = 1/9 := by
    simpa using norm_scaled r
  rcases diff_quad_count a b u v h with
    ⟨h0,h1,h2⟩|⟨h1,h0,h2⟩|⟨h2,h0,h1⟩|⟨h0,h1,h2⟩|⟨h1,h0,h2⟩|⟨h2,h0,h1⟩
  all_goals rw [h0,h1,h2]; push_cast
  · rw [← norm_scaled 0, ph0]; congr 1; linear_combination 2 * ω_cubic / 9
  · rw [← norm_scaled 1, ph1]; congr 1; linear_combination 2 * ω_cubic / 9
  · rw [← norm_scaled 2, ph2]; congr 1; linear_combination 2 * ω_cubic / 9
  · rw [← hneg 0, ph0]; congr 1; linear_combination 4 * ω_cubic / 9
  · rw [← hneg 1, ph1]; congr 1; linear_combination 4 * ω_cubic / 9
  · rw [← hneg 2, ph2]; congr 1; linear_combination 4 * ω_cubic / 9

lemma unbiased (b c : Fin 10) (hne : b ≠ c) (k l : Fin 9) :
    Complex.normSq (overlap b c k l) = 1/9 := by
  by_cases hb : b = 0
  · subst b
    have hc : c ≠ 0 := Ne.symm hne
    simpa [overlap, mbasis, hc] using norm_scaled (exponent c k l)
  by_cases hc : c = 0
  · subst c
    simpa [overlap, mbasis, hb] using norm_scaled (exponent b l k)
  rw [overlap_nonzero hb hc, sum_phase]
  simp only [countExp_eq]
  exact quad_norm _ _ _ _ (diff_coeff b c hb hc hne)

-- Projector overlaps give the first two moments for every input.
abbrev Mat := Matrix (Fin 9) (Fin 9) ℂ
abbrev Setting := Fin 10 × Fin 4
abbrev Input := Setting → Fin 3

def basisCol (b : Fin 10) (k : Fin 9) := fun x => mbasis b x k
def ray (b : Fin 10) (k : Fin 9) : Mat := vecMulVec (basisCol b k) (star (basisCol b k))

lemma ray_trace (b : Fin 10) (k : Fin 9) : (ray b k).trace = 1 := by
  rw [ray, trace_vecMulVec, dotProduct_comm]
  simpa [dotProduct, basisCol, overlap] using ortho b k k

lemma ray_pair (b c : Fin 10) (k l : Fin 9) :
    (ray b k * ray c l).trace = (Complex.normSq (overlap b c k l) : ℂ) := by
  rw [ray, ray, vecMulVec_mul_vecMulVec, trace_vecMulVec, ← Complex.mul_conj]
  change (basisCol b k) ⬝ᵥ (overlap b c k l • star (basisCol c l)) = _
  rw [dotProduct_smul]
  congr 1
  simp [overlap, dotProduct, basisCol, mul_comm]

lemma ray_herm (b : Fin 10) (k : Fin 9) : (ray b k).IsHermitian := by
  unfold IsHermitian
  ext x y
  simp [ray, vecMulVec, mul_comm]

def symbolRow (r : Fin 4) (j : Fin 3) := Finset.univ.filter (fun k => oa r k = j)

lemma row_card (r : Fin 4) (j : Fin 3) : (symbolRow r j).card = 3 := by
  simpa [symbolRow] using oa_row r j

lemma row_inter (r s : Fin 4) (hrs : r ≠ s) (j l : Fin 3) :
    ((symbolRow r j).filter fun k => oa s k = l).card = 1 := by
  simpa [symbolRow, Finset.filter_filter] using oa_pair r s hrs j l

def proj (i : Setting) (j : Fin 3) : Mat := ∑ k ∈ symbolRow i.2 j, ray i.1 k

lemma proj_apply (i : Setting) (j : Fin 3) (x y : Fin 9) :
    proj i j x y = ∑ k, if oa i.2 k = j then mbasis i.1 x k * star (mbasis i.1 y k) else 0 := by
  simp [proj, symbolRow, Matrix.sum_apply, ray, vecMulVec, basisCol, Finset.sum_filter]

lemma proj_trace (i : Setting) (j : Fin 3) : (proj i j).trace = 3 := by
  simp [proj, trace_sum, ray_trace, row_card]

lemma proj_pair (i t : Setting) (j l : Fin 3) (ha : i = t → j = l) :
    (proj i j * proj t l).trace = if i = t then 3 else 1 := by
  rcases i with ⟨b,r⟩
  rcases t with ⟨c,s⟩
  simp only [proj, Matrix.sum_mul, Matrix.mul_sum, trace_sum, ray_pair]
  by_cases h : b = c
  · subst c
    have one (k : Fin 9) :
        ∑ m ∈ symbolRow s l, (Complex.normSq (overlap b b k m) : ℂ) =
          if oa s k = l then 1 else 0 := by
      simp [ortho, apply_ite, symbolRow]
    rw [Finset.sum_comm]
    simp only [one]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hh : r = s
    · subst s
      have hj := ha rfl
      subst l
      simp [symbolRow, Finset.filter_filter, show (Finset.univ.filter (fun k => oa r k = j)).card = 3
        from row_card _ _]
    · simp [hh, row_inter r s hh j l]
  · simp [unbiased b c h, row_card, h]
    norm_num

def agg (a : Input) : Mat := ∑ i, proj i (a i)

lemma agg_trace (a : Input) : (agg a).trace = 120 := by
  simp [agg, trace_sum, proj_trace, Setting]
  norm_num

lemma agg_square (a : Input) : (agg a * agg a).trace = 1680 := by
  have aux (i t : Setting) : (proj i (a i) * proj t (a t)).trace =
      (if i = t then 2 else 0) + 1 := by
    rw [proj_pair _ _ _ _ (congrArg a)]
    split <;> norm_num
  simp only [agg, Matrix.sum_mul, Matrix.mul_sum, trace_sum, aux, Finset.sum_add_distrib]
  simp [Setting]
  norm_num

lemma agg_herm (a : Input) : (agg a).IsHermitian := by
  unfold IsHermitian
  simp only [agg, proj, conjTranspose_sum, (ray_herm _ _).eq]

def Q (a : Input) : Mat := (1/120 : ℂ) • agg a - (1/9 : ℂ) • (1 : Mat)

lemma Q_herm (a : Input) : (Q a).IsHermitian := by
  unfold IsHermitian
  simp [Q, (agg_herm a).eq]

lemma Q_trace (a : Input) : (Q a).trace = 0 := by
  simp only [Q, trace_sub, trace_smul, smul_eq_mul, agg_trace, Matrix.trace_one, Fintype.card_fin]
  norm_num

lemma Q_square (a : Input) : ((Q a)^2).trace = 1/180 := by
  simp only [Q, sq, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, trace_sub, trace_smul, smul_eq_mul, agg_square, agg_trace,
    Matrix.trace_one, Fintype.card_fin]
  norm_num

-- Each entry belongs to the rational span of one and the cubic root of unity.
def cyclo (z : ℂ) : Prop := ∃ u v : ℚ, z = u + v*ω

lemma cyclo.rat (u : ℚ) : cyclo u := ⟨u,0,by simp⟩
lemma cyclo.unit : cyclo (1 : ℂ) := ⟨1,0,by simp⟩
lemma cyclo.zero : cyclo (0 : ℂ) := ⟨0,0,by simp⟩
lemma cyclo.root : cyclo ω := ⟨0,1,by simp⟩

lemma cyclo.add {z w : ℂ} (hz : cyclo z) (hw : cyclo w) : cyclo (z + w) := by
  obtain ⟨a,b,rfl⟩ := hz
  obtain ⟨c,d,rfl⟩ := hw
  exact ⟨a+c,b+d,by push_cast; ring⟩

lemma cyclo.sub {z w : ℂ} (hz : cyclo z) (hw : cyclo w) : cyclo (z - w) := by
  obtain ⟨a,b,rfl⟩ := hz
  obtain ⟨c,d,rfl⟩ := hw
  exact ⟨a-c,b-d,by push_cast; ring⟩

lemma cyclo.mul {z w : ℂ} (hz : cyclo z) (hw : cyclo w) : cyclo (z * w) := by
  obtain ⟨a,b,rfl⟩ := hz
  obtain ⟨c,d,rfl⟩ := hw
  refine ⟨a*c-b*d,a*d+b*c-b*d,?_⟩
  push_cast
  linear_combination (b : ℂ) * (d : ℂ) * ω_cubic

lemma cyclo.conjugate {z : ℂ} (hz : cyclo z) : cyclo (star z) := by
  obtain ⟨a,b,rfl⟩ := hz
  rw [star_add,star_mul,ω_star,star_ratCast,star_ratCast,sq]
  exact (cyclo.rat _).add ((cyclo.root.mul cyclo.root).mul (cyclo.rat _))

lemma cyclo.sum {ι : Type} (s : Finset ι) (f : ι → ℂ) (h : ∀ x, cyclo (f x)) :
    cyclo (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact cyclo.zero
  | @insert x s hx ih => rw [Finset.sum_insert hx]; exact (h x).add ih

lemma cyclo.re_rat {z : ℂ} (h : cyclo z) : ∃ r : ℚ, z.re = (r : ℝ) := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨a-b/2,?_⟩
  simp [Complex.mul_re,ω_re]
  ring

lemma basis_cyclo (b : Fin 10) (x k : Fin 9) : cyclo (mbasis b x k) := by
  have h3 : cyclo (1/3 : ℂ) := by simpa using cyclo.rat (1/3)
  have hp (r : F) : cyclo (phase r) := by
    rcases tri r with rfl|rfl|rfl
    · rw [ph0]; exact cyclo.unit
    · rw [ph1]; exact cyclo.root
    · rw [ph2, sq]; exact cyclo.root.mul cyclo.root
  unfold mbasis
  split
  · split
    · exact cyclo.unit
    · exact cyclo.zero
  · exact h3.mul (hp _)

lemma Q_cyclo (a : Input) (x y : Fin 9) : cyclo (Q a x y) := by
  have h9 : cyclo (1/9 : ℂ) := by simpa using cyclo.rat (1/9)
  have h120 : cyclo (1/120 : ℂ) := by simpa using cyclo.rat (1/120)
  simp only [Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    agg, Matrix.sum_apply, proj_apply, Matrix.one_apply]
  apply cyclo.sub
  · apply h120.mul
    apply cyclo.sum
    intro i
    apply cyclo.sum
    intro k
    split
    · exact (basis_cyclo _ _ _).mul (basis_cyclo _ _ _).conjugate
    · exact cyclo.zero
  · apply h9.mul
    split
    · exact cyclo.unit
    · exact cyclo.zero

lemma cubic_rat (a : Input) : ∃ r : ℚ, ((Q a ^ 3).trace).re = (r : ℝ) := by
  apply cyclo.re_rat
  rw [Matrix.trace, show Q a ^ 3 = Q a * Q a * Q a by rw [pow_succ, sq]]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  apply cyclo.sum
  intro i
  apply cyclo.sum
  intro j
  apply cyclo.mul _ (Q_cyclo a j i)
  apply cyclo.sum
  intro k
  exact (Q_cyclo _ _ _).mul (Q_cyclo _ _ _)

-- Equality would force a rational number with square ten.
lemma conj_trace (U : unitary Mat) (M : Mat) :
    (Unitary.conjStarAlgAut ℂ Mat U M).trace = M.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, U.property.1, one_mul]

lemma moment {A : Mat} (h : A.IsHermitian) (n : ℕ) :
    ((A ^ n).trace).re = ∑ i, h.eigenvalues i ^ n := by
  have e := congrArg (fun X : Mat => X ^ n) h.spectral_theorem
  change A ^ n = _ at e
  rw [e, ← map_pow, conj_trace, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp [Complex.re_sum, ← Complex.ofReal_pow]

lemma no_square10 (q : ℚ) (hq : (q : ℝ)^2 = 10) : False := by
  have hir : Irrational (Real.sqrt 10) := by
    have h : ¬IsSquare (10 : ℕ) := by
      rintro ⟨m,hm⟩
      by_cases he : m ≤ 3
      · nlinarith
      · nlinarith
    simpa using (irrational_sqrt_natCast_iff.mpr h)
  apply hir
  refine ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hq]

lemma no_tie (x : ℝ) (h2 : x^2 = 2/405) (q : ℚ)
    (h3 : (q : ℝ) = 63/64*x^3) : False := by
  have hx : x = ((q * 1440 / 7 : ℚ) : ℝ) := by
    push_cast
    rw [h3]
    linear_combination -405 / 2 * x * h2
  apply no_square10 (45 * (q * 1440 / 7))
  push_cast at hx ⊢
  rw [← hx]
  nlinarith

lemma strict_square (f : Fin 9 → ℝ)
    (h1 : ∑ j, f j = 0) (h2 : ∑ j, f j ^ 2 = 1/180)
    (h3 : ∃ q : ℚ, ∑ j, f j ^ 3 = (q : ℝ)) (i : Fin 9) :
    f i ^ 2 < 2/405 := by
  let s := Finset.univ.erase i
  have hc : s.card = 8 := by simp [s]
  have e1 : ∑ j ∈ s, f j = -f i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),h1,zero_sub]
  have e2 : ∑ j ∈ s, f j ^ 2 = 1/180 - f i ^ 2 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), h2]
  have he : ∑ j ∈ s, (f j + f i / 8)^2 = 1/180 - 9/8*f i^2 := by
    calc
      _ = ∑ j ∈ s, (f j ^ 2 + f j * (f i/4) + (f i/8)^2) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, e1, e2,
          Finset.sum_const, hc, nsmul_eq_mul]
        norm_num
        ring
  have hn := Finset.sum_nonneg (s := s) (fun j _ => sq_nonneg (f j + f i/8))
  by_contra! hbad
  have ht : f i ^ 2 = 2/405 := by linarith
  have hz : ∑ j ∈ s, (f j + f i / 8)^2 = 0 := by linarith
  have eq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (f j + f i / 8))).mp hz
  obtain ⟨q,hq⟩ := h3
  apply no_tie (f i) ht q
  have heq : ∑ j ∈ s, f j ^ 3 = ∑ _j ∈ s, (-f i/8)^3 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := eq j hj
    have hh : f j = -f i/8 := by nlinarith
    rw [hh]
  rw [Finset.sum_const, hc, nsmul_eq_mul, Finset.sum_erase_eq_sub (Finset.mem_univ i),
    hq] at heq
  norm_num at heq
  linarith

def eig (a : Input) : Fin 9 → ℝ := (Q_herm a).eigenvalues

lemma eig_strict (a : Input) (i : Fin 9) : eig a i ^ 2 < 2/405 := by
  apply strict_square (eig a) _ _ _ i
  · simpa [eig, Q_trace] using (moment (Q_herm a) 1).symm
  · rw [show eig a = (Q_herm a).eigenvalues from rfl, ← moment, Q_square]
    norm_num
  · rw [show eig a = (Q_herm a).eigenvalues from rfl, ← moment]
    exact cubic_rat a

-- The worst eigenvalue over the finite input space gives one scaling for every word.
def radius : ℝ := Real.sqrt (5/2)

lemma radius_sq : radius^2 = 5/2 := Real.sq_sqrt (by norm_num)
lemma radius_gt : 1 < radius := by
  have : 0 ≤ radius := Real.sqrt_nonneg _
  nlinarith [radius_sq]

lemma room (t : ℝ) (ht : t^2 < 2/405) : 0 < 1/9 + radius * t := by
  have hs : (radius * t)^2 < (1/9 : ℝ)^2 := by
    rw [mul_pow, radius_sq]
    linarith
  by_contra! h
  nlinarith

lemma finite_factor {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, f i ^ 2 < 2/405) :
    ∃ K : ℝ, radius < K ∧ ∀ i, 0 ≤ 1/9 + K * f i := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hroom := room (f x) (hf x)
  have hw : ∃ K : ℝ, radius < K ∧ 0 ≤ 1/9 + K * f x := by
    by_cases h : f x < 0
    · refine ⟨(1/9) / (-f x), (lt_div_iff₀ (by linarith : 0 < -f x)).mpr (by linarith), ?_⟩
      have e := div_mul_cancel₀ (1/9 : ℝ) (neg_ne_zero.mpr h.ne)
      linarith
    · refine ⟨radius+1, by linarith, ?_⟩
      nlinarith
  obtain ⟨K,hK,hmin⟩ := hw
  refine ⟨K,hK,fun i => ?_⟩
  have hpos : 0 ≤ K := by linarith [radius_gt]
  exact hmin.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hx i (Finset.mem_univ i)) hpos))

lemma choose_factor :
    ∃ K : ℝ, radius < K ∧ ∀ a : Input, ∀ i : Fin 9, 0 ≤ 1/9 + K * eig a i := by
  obtain ⟨K,hK,h⟩ := finite_factor (fun x : Input × Fin 9 => eig x.1 x.2)
    (fun x => eig_strict x.1 x.2)
  exact ⟨K,hK,fun a i => h (a,i)⟩

def encoding (K : ℝ) (a : Input) : Mat :=
  (1/9 : ℂ) • (1 : Mat) + (K : ℂ) • Q a

lemma positive (K : ℝ) (a : Input) (h : ∀ i, 0 ≤ 1/9 + K * eig a i) :
    (encoding K a).PosSemidef := by
  let U := (Q_herm a).eigenvectorUnitary
  let d (i : Fin 9) : ℂ := ((1/9 + K * eig a i : ℝ) : ℂ)
  have hd : 0 ≤ d := fun i => by
    change (0 : ℂ) ≤ ((1/9 + K * eig a i : ℝ) : ℂ)
    exact_mod_cast h i
  have he : diagonal d = (1/9 : ℂ) • (1 : Mat) +
      (K : ℂ) • diagonal (RCLike.ofReal ∘ (Q_herm a).eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d, eig]
    · simp [hij]
  have hh : encoding K a = Unitary.conjStarAlgAut ℂ Mat U (diagonal d) := by
    rw [he, map_add, map_smul, map_smul, map_one]
    exact congrArg (fun B : Mat => (1/9 : ℂ) • (1 : Mat) + (K : ℂ) • B)
      (Q_herm a).spectral_theorem
  rw [hh, Unitary.conjStarAlgAut_apply]
  exact (Matrix.PosSemidef.diagonal hd).mul_mul_conjTranspose_same U.val

def center9 : Mat := fun x y => if x = y then 1 / (9 : ℂ) else 0

def mean9 (a : Input) : Mat := fun x y =>
  (∑ i : Setting, ∑ k : Fin 9, if oa i.2 k = a i then
    mbasis i.1 x k * star (mbasis i.1 y k) else 0) / (120 : ℂ)

lemma enc_apply (K : ℝ) (a : Input) (x y : Fin 9) :
    encoding K a x y = center9 x y + (K : ℂ) * (mean9 a x y - center9 x y) := by
  simp only [encoding, Q, center9, mean9, agg, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, proj_apply, Matrix.one_apply]
  split <;> ring

theorem enlarge :
    ∃ K : ℝ, radius < K ∧ ∀ (a : Input) (v : Fin 9 → ℂ),
      0 ≤ (∑ x, ∑ y, star (v x) * (center9 x y +
        (K : ℂ) * (mean9 a x y - center9 x y)) * v y).re := by
  obtain ⟨K,hK,h⟩ := choose_factor
  refine ⟨K,hK, fun a v => ?_⟩
  have hv := (positive K a (h a)).re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ encoding K a *ᵥ v).re at hv
  simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, enc_apply, mul_assoc]
    using hv

end Radial
end
