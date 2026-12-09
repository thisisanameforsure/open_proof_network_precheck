import Mathlib
import Defs.Local
import Nodes.«variant-9155ce5b».Context
open AtiyahSutcliffe

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
private theorem opn_directionLift_pos_smul (r : ℝ) (hr : 0 < r) (v : Point) :
    directionLift (r • v) = directionLift v := by
  have hden : ‖r • v‖ - (r • v) 2 = r * (‖v‖ - v 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    change r * ‖v‖ - r * v 2 = _
    ring
  have hnum : ((↑((r • v) 0) : ℂ) + ↑((r • v) 1) * Complex.I) =
      (r : ℂ) * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) := by
    change ((↑(r * v 0) : ℂ) + ↑(r * v 1) * Complex.I) = _
    push_cast
    ring
  unfold directionLift
  rw [hden]
  by_cases hz : ‖v‖ - v 2 = 0
  · simp [hz]
  · rw [if_neg (mul_ne_zero hr.ne' hz), if_neg hz]
    congr 1
    rw [hnum, Complex.ofReal_mul]
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')

private theorem opn_relocate_configuration {n : ℕ} (x : Fin n → Point)
    (hx : Function.Injective x) (c : Point) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Fin n → Point, Function.Injective y ∧
      (∀ i, y i ∈ Metric.ball c ε) ∧ pointPolynomial y = pointPolynomial x := by
  let M : ℝ := 1 + ∑ i : Fin n, ‖x i‖
  have hiM (i : Fin n) : ‖x i‖ < M := by
    have hle : ‖x i‖ ≤ ∑ j : Fin n, ‖x j‖ :=
      Finset.single_le_sum (f := fun j : Fin n => ‖x j‖)
        (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i)
    dsimp [M]
    linarith
  have hM : 0 < M := by
    have hle : 0 ≤ ∑ j : Fin n, ‖x j‖ := Finset.sum_nonneg fun j _ => norm_nonneg (x j)
    dsimp [M]
    linarith
  let r : ℝ := ε / M
  have hr : 0 < r := div_pos hε hM
  let y : Fin n → Point := fun i => c + r • x i
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i j hij
    have heq : r • x i = r • x j := add_left_cancel hij
    apply hx
    simpa [smul_smul, hr.ne'] using congrArg (fun v : Point => r⁻¹ • v) heq
  · intro i
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : y i - c = r • x i := by
      dsimp [y]
      abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc
      r * ‖x i‖ < r * M := mul_lt_mul_of_pos_left (hiM i) hr
      _ = ε := div_mul_cancel₀ ε hM.ne'
  · funext i
    unfold pointPolynomial
    apply Finset.prod_congr rfl
    intro j _
    have heq : y j - y i = r • (x j - x i) := by
      dsimp [y]
      rw [smul_sub]
      abel
    rw [heq, opn_directionLift_pos_smul r hr]


/-- Each positive-radius ball in Euclidean three-space contains an injective
    configuration of 69 points whose Atiyah polynomials are linearly dependent.
    Positive similarities preserve the ray lift used in the root statement. -/
theorem Opn.atiyah_singular_sixty_nine_point_configurations_in_every_open_ball :
    ∀ (c : AtiyahSutcliffe.Point) (ε : ℝ), 0 < ε → ∃ x : Fin 69 → AtiyahSutcliffe.Point,
      Function.Injective x ∧ (∀ i, x i ∈ Metric.ball c ε) ∧
      ¬ LinearIndependent ℂ (AtiyahSutcliffe.pointPolynomial x) := by
  -- approach: Transport one singular configuration by a positive homothety and a translation.
  -- licence: CDLA-Permissive-2.0
  -- label: A singular configuration of 69 distinct points
  -- claim: $\exists x : \{0,\ldots,68\} \to \mathbb R^3,\ x\text{ injective and }(P_i(x))_{i=0}^{68}\text{ linearly dependent}$
  -- The polynomials are formed using the direction lift of the original statement.
  have hsingular : ∃ x : Fin 69 → Point,
      Function.Injective x ∧ ¬ LinearIndependent ℂ (pointPolynomial x) := sorry
  obtain ⟨x, hx, hdep⟩ := hsingular
  intro c ε hε
  obtain ⟨y, hy, hball, hpoly⟩ := opn_relocate_configuration x hx c ε hε
  exact ⟨y, hy, hball, by simpa only [hpoly] using hdep⟩
