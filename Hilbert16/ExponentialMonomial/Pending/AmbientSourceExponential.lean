import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Exact differentiated source rule for exponentials -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology

private theorem differentiableAt_mapped_prod
    {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : List α) (G : α → V → ℂ) (x : V)
    (hG : ∀ a ∈ L, DifferentiableAt ℝ (G a) x) :
    DifferentiableAt ℝ (fun y => (L.map fun a => G a y).prod) x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hfun : (fun y => ((a :: L).map fun b => G b y).prod) =
        fun y => G a y * (L.map fun b => G b y).prod := by
      funext y
      simp [List.prod_cons]
    rw [hfun]
    exact (hG a (by simp)).mul (ih fun b hb => hG b (by simp [hb]))

private theorem differentiableAt_mapped_sum
    {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : List α) (G : α → V → ℂ) (x : V)
    (hG : ∀ a ∈ L, DifferentiableAt ℝ (G a) x) :
    DifferentiableAt ℝ (fun y => (L.map fun a => G a y).sum) x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hfun : (fun y => ((a :: L).map fun b => G b y).sum) =
        fun y => G a y + (L.map fun b => G b y).sum := by
      funext y
      simp [List.sum_cons]
    rw [hfun]
    exact (hG a (by simp)).add (ih fun b hb => hG b (by simp [hb]))

private theorem fderiv_mapped_sum
    {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : List α) (G : α → V → ℂ) (x v : V)
    (hG : ∀ a ∈ L, DifferentiableAt ℝ (G a) x) :
    fderiv ℝ (fun y => (L.map fun a => G a y).sum) x v =
      (L.map fun a => fderiv ℝ (G a) x v).sum := by
  induction L with
  | nil => simp [fderiv_fun_const]
  | cons a L ih =>
    have ha : DifferentiableAt ℝ (G a) x := hG a (by simp)
    have hL : ∀ b ∈ L, DifferentiableAt ℝ (G b) x := fun b hb => hG b (by simp [hb])
    have hfun : (fun y => ((a :: L).map fun b => G b y).sum) =
        fun y => G a y + (L.map fun b => G b y).sum := by
      funext y
      simp [List.sum_cons]
    rw [hfun, fderiv_fun_add ha (differentiableAt_mapped_sum L G x hL)]
    simp only [add_apply, List.map_cons, List.sum_cons]
    exact congrArg (fderiv ℝ (G a) x v + ·) (ih hL)

/-- Derivative of a finite product, with one omitted factor at each index. -/
private theorem fderiv_mapped_prod
    {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : List α) (G : α → V → ℂ) (x v : V)
    (hG : ∀ a ∈ L, DifferentiableAt ℝ (G a) x) :
    fderiv ℝ (fun y => (L.map fun a => G a y).prod) x v =
      ((List.finRange L.length).map fun i =>
        ((L.eraseIdx i.val).map fun a => G a x).prod *
          fderiv ℝ (G (L.get i)) x v).sum := by
  rw [fderiv_list_prod' (f := G) (l := L) (x := x) hG, sum_apply, Fin.sum_univ_def]
  apply list_sum_congr
  intro i _
  simp only [smul_apply, op_smul_eq_smul, smul_eq_mul, List.get_eq_getElem, Fin.getElem_fin]
  rw [List.eraseIdx_eq_take_drop_succ, List.map_append, List.prod_append, Nat.succ_eq_one_add,
    Nat.add_comm 1 (i : ℕ)]
  ring

private theorem fderiv_sourceBlock
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ComplexSpace d → ℂ) (input : V → ComplexSpace d) (x v : V)
    (c : ℂ) (us : List (List (ComplexDerivativeSlot d)))
    (hfac : ∀ u ∈ us, DifferentiableAt ℝ
      (fun y => complexIndependentJet u f (input y)) x)
    (hbase : DifferentiableAt ℝ (fun y => complexIndependentJet [] f (input y)) x) :
    fderiv ℝ (fun y => c * (((us.map fun u => complexIndependentJet u f (input y)).prod) *
        Complex.exp (f (input y)))) x v =
      ((({ sourceWord := [], coefficient := c, factorWords := us } ::
          (List.finRange us.length).map fun i =>
            ({ sourceWord := us.get i, coefficient := c,
                factorWords := us.eraseIdx i.val } : ExponentialSourceTerm d))).map
          fun p => p.factor f (input x) *
            fderiv ℝ (fun y => complexIndependentJet p.sourceWord f (input y)) x v).sum := by
  set G : List (ComplexDerivativeSlot d) → V → ℂ :=
    fun u y => complexIndependentJet u f (input y)
  set P : V → ℂ := fun y => (us.map fun u => G u y).prod
  have hP : DifferentiableAt ℝ P x := differentiableAt_mapped_prod us G x hfac
  have hExp : DifferentiableAt ℝ (fun y => Complex.exp (G [] y)) x := hbase.cexp
  have hmul : DifferentiableAt ℝ (fun y => P y * Complex.exp (G [] y)) x := hP.mul hExp
  have hfun : (fun y => c * (((us.map fun u => complexIndependentJet u f (input y)).prod) *
      Complex.exp (f (input y)))) =
      fun y => c * (P y * Complex.exp (G [] y)) := by
    funext y
    rfl
  rw [hfun, fderiv_const_mul hmul c]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_fun_mul hP hExp]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hbase.hasFDerivAt.cexp.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_mapped_prod us G x v hfac]
  have halg :
      c * (P x * (Complex.exp (G [] x) * fderiv ℝ (G []) x v) +
          Complex.exp (G [] x) *
            ((List.finRange us.length).map fun i =>
              ((us.eraseIdx i.val).map fun u => G u x).prod *
                fderiv ℝ (G (us.get i)) x v).sum) =
        ((c * P x) * Complex.exp (G [] x)) * fderiv ℝ (G []) x v +
          ((List.finRange us.length).map fun i =>
            ((c * ((us.eraseIdx i.val).map fun u => G u x).prod) *
                Complex.exp (G [] x)) *
              fderiv ℝ (G (us.get i)) x v).sum := by
    rw [mul_add]
    congr 1
    · ring
    · rw [← mul_assoc, ← list_sum_map_mul_left]
      apply list_sum_congr
      intro i _
      ring
  rw [halg]
  dsimp only [ExponentialSourceTerm.factor]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  rfl

private theorem list_sum_defect_combine
    {α : Type*} (L : List α) (coeff A B : α → ℂ) (c : ℂ) :
    (L.map fun a => coeff a * A a).sum - c * (L.map fun a => coeff a * B a).sum =
      (L.map fun a => coeff a * (A a - c * B a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    calc
      coeff a * A a + (L.map fun b => coeff b * A b).sum -
          c * (coeff a * B a + (L.map fun b => coeff b * B b).sum)
        = coeff a * A a + (L.map fun b => coeff b * A b).sum -
            (c * (coeff a * B a) + c * (L.map fun b => coeff b * B b).sum) := by
          rw [mul_add]
      _ = coeff a * A a - c * (coeff a * B a) +
            ((L.map fun b => coeff b * A b).sum -
              c * (L.map fun b => coeff b * B b).sum) := by ring
      _ = coeff a * (A a - c * B a) +
            (L.map fun b => coeff b * (A b - c * B b)).sum := by
          rw [ih]
          ring
      _ = _ := by simp

/-- Apply expJetForm_correct near the actual input, then differentiate its
finite products and exponential factor along both supplied directions. The
indexed omitted factor gives the corresponding ambient source defect; the
exponential factor gives the empty-word source. Keep all indexed copies and
coefficients exactly. This is one formula for independent and path defects.
Source: 04-calculus.tex:356–367,407–452. -/
theorem ambientSourceDefect_exp {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (vIm vRe : V) (input : V → ComplexSpace d) (x : V)
    (hx : input x ∈ U) (hinput : DifferentiableAt ℝ input x)
    (word : List (ComplexDerivativeSlot d)) :
    ambientSourceDefect vIm vRe input x (fun y => Complex.exp (f y)) word =
      ((exponentialSourceForm word).map fun p =>
        p.factor f (input x) * ambientSourceDefect vIm vRe input x f p.sourceWord).sum := by
  have hjet : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u f) y := by
    intro u y hy
    exact ((independentJet_smooth hU hf u).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)
  have hcomp : ∀ u, DifferentiableAt ℝ (fun y => complexIndependentJet u f (input y)) x := by
    intro u
    exact DifferentiableAt.comp (f := input) (g := complexIndependentJet u f) (x := x)
      (hjet u (input x) hx) hinput
  have hnear : ∀ᶠ y in 𝓝 x, input y ∈ U :=
    hinput.continuousAt.eventually_mem (hU.mem_nhds hx)
  let summand : ℂ × List (List (ComplexDerivativeSlot d)) → V → ℂ := fun p y =>
    p.1 * (((p.2.map fun u => complexIndependentJet u f (input y)).prod) *
      Complex.exp (f (input y)))
  have heq : (fun y => complexIndependentJet word (fun z => Complex.exp (f z)) (input y)) =ᶠ[𝓝 x]
      fun y => ((expJetForm word).map fun p => summand p y).sum := by
    filter_upwards [hnear] with y hy
    rw [expJetForm_correct word f U hU hjet (input y) hy, expJetEval_mul_exp]
  have hsummand : ∀ p ∈ expJetForm word, DifferentiableAt ℝ (summand p) x := by
    intro p _
    obtain ⟨c, us⟩ := p
    exact ((differentiableAt_mapped_prod us
      (fun u y => complexIndependentJet u f (input y)) x fun u _ => hcomp u).mul
      (hcomp []).cexp).const_mul c
  have hdir : ∀ v,
      fderiv ℝ (fun y => complexIndependentJet word (fun z => Complex.exp (f z)) (input y)) x v =
        ((exponentialSourceForm word).map fun p =>
          p.factor f (input x) *
            fderiv ℝ (fun y => complexIndependentJet p.sourceWord f (input y)) x v).sum := by
    intro v
    rw [heq.fderiv_eq, fderiv_mapped_sum (expJetForm word) summand x v hsummand]
    rw [show exponentialSourceForm word = (expJetForm word).flatMap (fun p =>
        { sourceWord := [], coefficient := p.1, factorWords := p.2 } ::
          (List.finRange p.2.length).map fun i =>
            { sourceWord := p.2.get i, coefficient := p.1,
              factorWords := p.2.eraseIdx i.val }) from rfl]
    rw [List.map_flatMap, list_sum_flatMap]
    apply list_sum_congr
    intro p _
    obtain ⟨c, us⟩ := p
    simpa [summand] using fderiv_sourceBlock f input x v c us
      (fun u _ => hcomp u) (hcomp [])
  unfold ambientSourceDefect
  rw [hdir vIm, hdir vRe]
  simpa [ambientSourceDefect] using list_sum_defect_combine (exponentialSourceForm word)
    (fun p => p.factor f (input x))
    (fun p => fderiv ℝ (fun y => complexIndependentJet p.sourceWord f (input y)) x vIm)
    (fun p => fderiv ℝ (fun y => complexIndependentJet p.sourceWord f (input y)) x vRe)
    Complex.I

end Hilbert16.ExponentialMonomial
