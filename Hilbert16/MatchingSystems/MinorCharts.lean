import Hilbert16.Blueprint.Matching.ExpressionRegularity
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Matching.WordData.WordMinorChart
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.Minors
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.MatchingSystems.WordGeometry
/-!
# Maximal-minor charts of open systems

A chart for one maximal minor of the unknown Jacobian keeps the original equations and
margins and adds the square of the minor determinant as a margin. The determinant is a
finite differential expression in the original equations, and also a terminal expression
when the system has a terminal presentation. Generated systems of the chart are generated
systems of the original system with one more margin, so absolute zero finiteness passes to
the chart.
-/

noncomputable section

namespace Hilbert16.MatchingSystems

open Hilbert16.Blueprint Set Filter
open scoped Topology

section Expressions

variable {a n m extra : ℕ} {S : OpenSystem a n m}

/-- A finite sum of differential expressions. -/
def expressionSum : List (OpenSystem.Expression S extra) → OpenSystem.Expression S extra
  | [] => .constant 0
  | e :: es => .add e (expressionSum es)

/-- A finite product of differential expressions. -/
def expressionProd : List (OpenSystem.Expression S extra) → OpenSystem.Expression S extra
  | [] => .constant 1
  | e :: es => .mul e (expressionProd es)

theorem eval_expressionSum (l : List (OpenSystem.Expression S extra)) (z : Space (a + n + extra)) :
    (expressionSum l).eval z = (l.map fun e => e.eval z).sum := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [expressionSum, OpenSystem.Expression.eval, ih]

theorem eval_expressionProd (l : List (OpenSystem.Expression S extra))
    (z : Space (a + n + extra)) :
    (expressionProd l).eval z = (l.map fun e => e.eval z).prod := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [expressionProd, OpenSystem.Expression.eval, ih]

/-- The Leibniz determinant of a square array of differential expressions. -/
def expressionDet {k : ℕ} (A : Fin k → Fin k → OpenSystem.Expression S extra) :
    OpenSystem.Expression S extra :=
  expressionSum ((Finset.univ : Finset (Equiv.Perm (Fin k))).toList.map fun σ =>
    .mul (.constant ((Equiv.Perm.sign σ : ℤ) : ℝ))
      (expressionProd ((List.finRange k).map fun r => A (σ r) r)))

theorem eval_expressionDet {k : ℕ} (A : Fin k → Fin k → OpenSystem.Expression S extra)
    (z : Space (a + n + extra)) :
    (expressionDet A).eval z = (Matrix.of fun r s => (A r s).eval z).det := by
  classical
  let f : Equiv.Perm (Fin k) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r, (A (σ r) r).eval z
  calc
    (expressionDet A).eval z = (Finset.univ.toList.map f).sum := by
      rw [expressionDet, eval_expressionSum]
      apply congrArg List.sum
      simp only [List.map_map, Function.comp_apply]
      apply List.map_congr_left
      intro σ _
      change ((OpenSystem.Expression.constant _).mul
        (expressionProd ((List.finRange k).map fun r => A (σ r) r))).eval z = f σ
      simp only [f, OpenSystem.Expression.eval, eval_expressionProd, List.map_map,
        Function.comp_apply]
      apply congrArg (fun w : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * w)
      apply congrArg List.prod
      apply List.map_congr_left
      intro r _
      rfl
    _ = ∑ σ : Equiv.Perm (Fin k), f σ := by
      change (Finset.univ.val.toList.map f).sum = _
      rw [Multiset.sum_map_toList, ← Finset.sum_eq_multiset_sum]
    _ = (Matrix.of fun r s => (A r s).eval z).det := by
      rw [Matrix.det_apply']
      simp [f, Matrix.of_apply]

theorem regularAt_expressionSum (l : List (OpenSystem.Expression S extra))
    (z : Space (a + n + extra)) (h : ∀ e ∈ l, e.RegularAt z) : (expressionSum l).RegularAt z := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    exact ⟨h e (by simp), ih fun f hf => h f (by simp [hf])⟩

theorem regularAt_expressionProd (l : List (OpenSystem.Expression S extra))
    (z : Space (a + n + extra)) (h : ∀ e ∈ l, e.RegularAt z) :
    (expressionProd l).RegularAt z := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    exact ⟨h e (by simp), ih fun f hf => h f (by simp [hf])⟩

theorem regularAt_expressionDet {k : ℕ} (A : Fin k → Fin k → OpenSystem.Expression S extra)
    (z : Space (a + n + extra)) (h : ∀ r s, (A r s).RegularAt z) :
    (expressionDet A).RegularAt z := by
  apply regularAt_expressionSum
  intro e he
  rcases List.mem_map.mp he with ⟨σ, -, rfl⟩
  refine ⟨trivial, regularAt_expressionProd _ _ ?_⟩
  intro f hf
  rcases List.mem_map.mp hf with ⟨r, -, rfl⟩
  exact h _ _

end Expressions

theorem append_zero_single {a n : ℕ} (l : Fin n) :
    Fin.append (0 : Space a) (Pi.single l (1 : ℝ)) = Pi.single (Fin.natAdd a l) 1 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]
    rw [Pi.single_apply, if_neg]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · simp only [Fin.append_right]
    rw [Pi.single_apply, Pi.single_apply]
    simp [Fin.natAdd_inj]

/-- Projection to the original coordinates as a continuous linear map. -/
def originalCLM (a n extra : ℕ) : Space (a + n + extra) →L[ℝ] Space (a + n) :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (a + n + extra) => ℝ) (Fin.castAdd extra j)

theorem originalCLM_apply {a n m extra : ℕ} (S : OpenSystem a n m) (z : Space (a + n + extra)) :
    originalCLM a n extra z = S.original extra z := rfl

theorem originalCLM_single {a n extra : ℕ} (i : Fin (a + n)) :
    originalCLM a n extra (Pi.single (Fin.castAdd extra i) 1) = Pi.single i 1 := by
  funext j
  simp only [originalCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
  rw [Pi.single_apply, Pi.single_apply]
  simp [Fin.castAdd_inj]

/-- Reindexing to a generated space with no additional coordinates. -/
def reindexZero {a n : ℕ} (z : Space (a + n)) : Space (a + n + 0) :=
  fun j => z ⟨j.val, by simpa using j.isLt⟩

theorem original_reindexZero {a n m : ℕ} (S : OpenSystem a n m) (z : Space (a + n)) :
    S.original 0 (reindexZero z) = z := by
  funext j
  rfl

theorem continuous_reindexZero {a n : ℕ} : Continuous (reindexZero (a := a) (n := n)) :=
  continuous_pi fun j => continuous_apply _

theorem analyticAt_reindexZero {a n : ℕ} (z : Space (a + n)) :
    AnalyticAt ℝ (reindexZero (a := a) (n := n)) z := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (a + n) => ℝ)
    ⟨j.val, by simpa using j.isLt⟩).analyticAt z

section Charts

variable {a n m : ℕ} (S : OpenSystem a n m) (c : Fin m ↪ Fin n)

/-- The selected square block of the unknown Jacobian. -/
def partialMatrix (z : Space (a + n)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r s => fderiv ℝ (fun w => S.equation w r) z (Pi.single (Fin.natAdd a (c s)) 1)

/-- The selected minor determinant as a finite differential expression. -/
def minorExpression (extra : ℕ) : OpenSystem.Expression S extra :=
  expressionDet fun r s =>
    .differentiate (Fin.castAdd extra (Fin.natAdd a (c s))) (.equation r)

theorem regularAt_minorExpression (extra : ℕ) (z : Space (a + n + extra)) :
    (minorExpression S c extra).RegularAt z :=
  regularAt_expressionDet _ _ fun _ _ => trivial

theorem fderiv_component {k l : ℕ} {F : Space k → Space l} {z : Space k}
    (hF : DifferentiableAt ℝ F z) (r : Fin l) (v : Space k) :
    fderiv ℝ (fun w => F w r) z v = fderiv ℝ F z v r := by
  have h : HasFDerivAt (fun w => F w r)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l => ℝ) r).comp (fderiv ℝ F z)) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l => ℝ) r).hasFDerivAt.comp z
      hF.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem eval_minorExpression {extra : ℕ} (z : Space (a + n + extra))
    (hz : S.original extra z ∈ S.domain) :
    (minorExpression S c extra).eval z = (partialMatrix S c (S.original extra z)).det := by
  rw [minorExpression, eval_expressionDet]
  congr 1
  funext r s
  simp only [Matrix.of_apply, partialMatrix, OpenSystem.Expression.eval]
  have hd : DifferentiableAt ℝ S.equation (S.original extra z) :=
    (S.equation_analytic _ hz).differentiableAt
  have hr : HasFDerivAt (fun w => S.equation w r)
      (fderiv ℝ (fun w => S.equation w r) (S.original extra z)) (originalCLM a n extra z) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).differentiableAt.comp _
      hd).hasFDerivAt
  have h := hr.comp z (originalCLM a n extra).hasFDerivAt
  have heq : (fun w => S.equation w r) ∘ originalCLM a n extra =
      fun z => S.equation (S.original extra z) r := rfl
  rw [heq] at h
  rw [h.fderiv, ContinuousLinearMap.comp_apply, originalCLM_single]

theorem minorMatrix_eq_partialMatrix (p : Space a) (x : Space n)
    (hd : DifferentiableAt ℝ S.equation (Fin.append p x)) :
    minorMatrix (fderiv ℝ (fun y => S.equation (Fin.append p y)) x) c =
      partialMatrix S c (Fin.append p x) := by
  have h := hd.hasFDerivAt.comp x (hasFDerivAt_append_right p x)
  ext r s
  simp only [minorMatrix, partialMatrix, Matrix.of_apply]
  rw [fderiv_component hd, show (fun y => S.equation (Fin.append p y)) =
    S.equation ∘ fun y => Fin.append p y from rfl, h.fderiv]
  simp [append_zero_single]

/-- The minor determinant as a function of the original coordinates. -/
def minorDet (z : Space (a + n)) : ℝ := (minorExpression S c 0).eval (reindexZero z)

theorem minorDet_eq (z : Space (a + n)) (hz : z ∈ S.domain) :
    minorDet S c z = (partialMatrix S c z).det := by
  rw [minorDet, eval_minorExpression S c (reindexZero z) (by rwa [original_reindexZero]),
    original_reindexZero]

theorem analyticAt_minorDet (z : Space (a + n)) (hz : z ∈ S.domain) :
    AnalyticAt ℝ (minorDet S c) z :=
  (OpenSystem.Expression.analyticAt_eval _ _ (by rwa [original_reindexZero])
    (regularAt_minorExpression S c 0 _)).comp (analyticAt_reindexZero z)

/-- The open system on one maximal-minor chart. -/
def chartSystem : OpenSystem a n m where
  domain := {z | z ∈ S.domain ∧ 0 < minorDet S c z ^ 2}
  domain_open := by
    have hc : ContinuousOn (fun z => minorDet S c z ^ 2) S.domain := fun z hz =>
      ((analyticAt_minorDet S c z hz).continuousAt.pow 2).continuousWithinAt
    exact hc.isOpen_inter_preimage S.domain_open isOpen_Ioi
  equation := S.equation
  equation_analytic := S.equation_analytic.mono fun z hz => hz.1
  marginCount := S.marginCount + 1
  margin := Fin.snoc S.margin fun z => minorDet S c z ^ 2
  margin_analytic := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      exact fun z hz => (analyticAt_minorDet S c z hz.1).pow 2
    · simp only [Fin.snoc_castSucc]
      exact (S.margin_analytic i).mono fun z hz => hz.1
  margin_positive := by
    intro z hz j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]; exact hz.2
    · simp only [Fin.snoc_castSucc]; exact S.margin_positive z hz.1 i
  positive_margin_complete := by
    intro z b hz hb hm
    have hbS : b ∈ S.domain := by
      apply S.positive_margin_complete z b (fun k => (hz k).1) hb
      intro i
      obtain ⟨c', hc', hk⟩ := hm i.castSucc
      exact ⟨c', hc', fun k => by simpa [Fin.snoc_castSucc] using hk k⟩
    refine ⟨hbS, ?_⟩
    obtain ⟨c', hc', hk⟩ := hm (Fin.last _)
    have hcont : ContinuousAt (fun z => minorDet S c z ^ 2) b :=
      (analyticAt_minorDet S c b hbS).continuousAt.pow 2
    have hlim := hcont.tendsto.comp hb
    have hge : c' ≤ minorDet S c b ^ 2 :=
      ge_of_tendsto hlim (Eventually.of_forall fun k => by simpa [Fin.snoc_last] using hk k)
    linarith

theorem chartSystem_equation : (chartSystem S c).equation = S.equation := rfl

theorem mem_chartSystem_domain (z : Space (a + n)) :
    z ∈ (chartSystem S c).domain ↔ z ∈ S.domain ∧ 0 < minorDet S c z ^ 2 := Iff.rfl

theorem chartSystem_rowRegular (hmn : m ≤ n) : (chartSystem S c).RowRegular := by
  refine ⟨hmn, fun p x hx => ?_⟩
  obtain ⟨⟨hdom, hpos⟩, -⟩ := hx
  have hne : minorDet S c (Fin.append p x) ≠ 0 := by
    intro h; rw [h] at hpos; simp at hpos
  rw [minorDet_eq S c _ hdom] at hne
  apply surjective_of_minor_det_ne_zero _ c
  change (minorMatrix (fderiv ℝ (fun y => S.equation (Fin.append p y)) x) c).det ≠ 0
  rwa [minorMatrix_eq_partialMatrix S c p x (S.equation_analytic _ hdom).differentiableAt]

theorem mem_chartSystem_fiber {p : Space a} {x : Space n} (hx : x ∈ S.fiber p)
    (hdet : (minorMatrix (fderiv ℝ (fun y => S.equation (Fin.append p y)) x) c).det ≠ 0) :
    x ∈ (chartSystem S c).fiber p := by
  obtain ⟨hdom, hzero⟩ := hx
  refine ⟨⟨hdom, ?_⟩, hzero⟩
  rw [minorMatrix_eq_partialMatrix S c p x (S.equation_analytic _ hdom).differentiableAt,
    ← minorDet_eq S c _ hdom] at hdet
  positivity

/-- The squared minor determinant as a margin expression. -/
def minorSquare (extra : ℕ) : OpenSystem.Expression S extra :=
  .mul (minorExpression S c extra) (minorExpression S c extra)

/-- Translate a chart expression to an expression of the original system. -/
def chartTranslate {extra : ℕ} :
    OpenSystem.Expression (chartSystem S c) extra → OpenSystem.Expression S extra
  | .constant r => .constant r
  | .coordinate j => .coordinate j
  | .equation j => .equation j
  | .margin j => Fin.lastCases (motive := fun _ => OpenSystem.Expression S extra)
      (minorSquare S c extra) (fun i => .margin i) j
  | .add f g => .add (chartTranslate f) (chartTranslate g)
  | .mul f g => .mul (chartTranslate f) (chartTranslate g)
  | .inv f => .inv (chartTranslate f)
  | .differentiate j f => .differentiate j (chartTranslate f)

theorem original_continuous {extra : ℕ} : Continuous (S.original extra) :=
  (originalCLM a n extra).continuous

theorem chartTranslate_spec {extra : ℕ} (e : OpenSystem.Expression (chartSystem S c) extra) :
    ∀ z, S.original extra z ∈ (chartSystem S c).domain →
      (chartTranslate S c e).eval z = e.eval z ∧
        ((chartTranslate S c e).RegularAt z ↔ e.RegularAt z) := by
  have hopen : IsOpen {z : Space (a + n + extra) | S.original extra z ∈ (chartSystem S c).domain} :=
    (chartSystem S c).domain_open.preimage (original_continuous S)
  induction e with
  | constant r => intro z _; exact ⟨rfl, Iff.rfl⟩
  | coordinate j => intro z _; exact ⟨rfl, Iff.rfl⟩
  | equation j => intro z _; exact ⟨rfl, Iff.rfl⟩
  | margin j =>
    intro z hz
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [chartTranslate, Fin.lastCases_last]
      refine ⟨?_, ⟨fun _ => trivial, fun _ => ⟨regularAt_minorExpression S c _ _,
        regularAt_minorExpression S c _ _⟩⟩⟩
      simp only [minorSquare, OpenSystem.Expression.eval]
      change _ = (chartSystem S c).margin (Fin.last _) (S.original extra z)
      simp only [chartSystem, Fin.snoc_last]
      rw [eval_minorExpression S c z hz.1, minorDet_eq S c _ hz.1]
      ring
    · simp only [chartTranslate, Fin.lastCases_castSucc]
      refine ⟨?_, Iff.rfl⟩
      simp only [OpenSystem.Expression.eval]
      change _ = (chartSystem S c).margin i.castSucc (S.original extra z)
      simp only [chartSystem, Fin.snoc_castSucc]
  | add f g hf hg =>
    intro z hz
    obtain ⟨hf1, hf2⟩ := hf z hz
    obtain ⟨hg1, hg2⟩ := hg z hz
    exact ⟨by simp only [chartTranslate, OpenSystem.Expression.eval, hf1, hg1],
      by simp only [chartTranslate, OpenSystem.Expression.RegularAt, hf2, hg2]⟩
  | mul f g hf hg =>
    intro z hz
    obtain ⟨hf1, hf2⟩ := hf z hz
    obtain ⟨hg1, hg2⟩ := hg z hz
    exact ⟨by simp only [chartTranslate, OpenSystem.Expression.eval, hf1, hg1],
      by simp only [chartTranslate, OpenSystem.Expression.RegularAt, hf2, hg2]⟩
  | inv f hf =>
    intro z hz
    obtain ⟨hf1, hf2⟩ := hf z hz
    exact ⟨by simp only [chartTranslate, OpenSystem.Expression.eval, hf1],
      by simp only [chartTranslate, OpenSystem.Expression.RegularAt, hf1, hf2]⟩
  | differentiate j f hf =>
    intro z hz
    have hev : (chartTranslate S c f).eval =ᶠ[𝓝 z] f.eval := by
      filter_upwards [hopen.mem_nhds hz] with y hy
      exact (hf y hy).1
    exact ⟨by simp only [chartTranslate, OpenSystem.Expression.eval, hev.fderiv_eq],
      by simp only [chartTranslate, OpenSystem.Expression.RegularAt, (hf z hz).2]⟩

/-- A generated chart system is a generated system of the original system with the squared
minor as one more margin. -/
def chartGenerated {extra : ℕ} (G : OpenSystem.Generated (chartSystem S c) extra) :
    OpenSystem.Generated S extra where
  equations := G.equations.map (chartTranslate S c)
  margins := G.margins.map (chartTranslate S c) ++ [minorSquare S c extra]

theorem chartGenerated_zeros {extra : ℕ} (G : OpenSystem.Generated (chartSystem S c) extra) :
    (chartGenerated S c G).zeros = G.zeros := by
  ext z
  simp only [OpenSystem.Generated.zeros, OpenSystem.Generated.domain, chartGenerated,
    Set.mem_ofPred_eq, List.mem_map, List.mem_append, List.mem_singleton, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨⟨hS, heqs, hmar⟩, hzero, hvals⟩
    have hsq := hmar (minorSquare S c extra) (Or.inr rfl)
    have hchart : S.original extra z ∈ (chartSystem S c).domain := by
      refine ⟨hS, ?_⟩
      have h := hsq.2
      simp only [minorSquare, OpenSystem.Expression.eval] at h
      rw [eval_minorExpression S c z hS, ← minorDet_eq S c _ hS] at h
      nlinarith [h]
    refine ⟨⟨hchart, fun e he => ((chartTranslate_spec S c e z hchart).2).mp (heqs e he), ?_⟩,
      hzero, fun e he => ?_⟩
    · intro e he
      have h := hmar (chartTranslate S c e) (Or.inl ⟨e, he, rfl⟩)
      obtain ⟨h1, h2⟩ := chartTranslate_spec S c e z hchart
      exact ⟨h2.mp h.1, h1 ▸ h.2⟩
    · rw [← (chartTranslate_spec S c e z hchart).1]
      exact hvals e he
  · rintro ⟨⟨hchart₀, heqs, hmar⟩, hzero, hvals⟩
    have hchart : S.original extra z ∈ (chartSystem S c).domain := hchart₀
    refine ⟨⟨hchart.1, fun e he => ((chartTranslate_spec S c e z hchart).2).mpr (heqs e he), ?_⟩,
      hzero, fun e he => ?_⟩
    · intro e he
      rcases he with ⟨e', he', rfl⟩ | rfl
      · obtain ⟨h1, h2⟩ := chartTranslate_spec S c e' z hchart
        exact ⟨h2.mpr (hmar e' he').1, h1.symm ▸ (hmar e' he').2⟩
      · refine ⟨⟨regularAt_minorExpression S c _ _, regularAt_minorExpression S c _ _⟩, ?_⟩
        simp only [minorSquare, OpenSystem.Expression.eval]
        rw [eval_minorExpression S c z hchart.1, ← minorDet_eq S c _ hchart.1]
        nlinarith [hchart.2]
    · rw [(chartTranslate_spec S c e z hchart).1]
      exact hvals e he

theorem chartSystem_absoluteZeroClosure (h : S.AbsoluteZeroClosure) :
    (chartSystem S c).AbsoluteZeroClosure := by
  intro extra G
  have := h extra (chartGenerated S c G)
  rwa [chartGenerated_zeros] at this

/-- The minor determinant of a terminal presentation, as a terminal expression. -/
def terminalMinor (E : TerminalSystem S) : TerminalExpression E.call :=
  terminalDet fun r s => TerminalExpression.partialDeriv (Fin.natAdd a (c s)) (E.equation r)

theorem eval_terminalMinor (E : TerminalSystem S) (z : Space (a + n)) (hz : z ∈ S.domain) :
    (terminalMinor S c E).eval z = (partialMatrix S c z).det := by
  rw [terminalMinor, eval_terminalDet]
  congr 1
  ext r s
  simp only [Matrix.of_apply, partialMatrix]
  rw [TerminalExpression.eval_partialDeriv _ _ (E.equation_regular z hz r)]
  have hev : (E.equation r).eval =ᶠ[𝓝 z] fun w => S.equation w r := by
    filter_upwards [S.domain_open.mem_nhds hz] with w hw
    rw [E.equation_identity w hw]
  rw [hev.fderiv_eq]

theorem regularAt_terminalMinor (E : TerminalSystem S) (z : Space (a + n)) (hz : z ∈ S.domain) :
    (terminalMinor S c E).RegularAt z :=
  regularAt_terminalDet _ _ fun r _ =>
    TerminalExpression.regularAt_partialDeriv _ _ (E.equation_regular z hz r)

/-- A terminal presentation of a system presents each of its maximal-minor charts. -/
def chartTerminal (E : TerminalSystem S) : TerminalSystem (chartSystem S c) where
  callCount := E.callCount
  call := E.call
  equation := E.equation
  margin := Fin.snoc E.margin (.mul (terminalMinor S c E) (terminalMinor S c E))
  equation_identity := fun z hz => E.equation_identity z hz.1
  margin_identity := by
    intro z hz j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [chartSystem, Fin.snoc_last, TerminalExpression.eval]
      rw [eval_terminalMinor S c E z hz.1, minorDet_eq S c z hz.1]
      ring
    · simp only [chartSystem, Fin.snoc_castSucc]
      exact E.margin_identity z hz.1 i
  equation_regular := fun z hz => E.equation_regular z hz.1
  margin_regular := by
    intro z hz
    change ∀ j : Fin (S.marginCount + 1),
      (Fin.snoc (α := fun _ => TerminalExpression E.call) E.margin
        (.mul (terminalMinor S c E) (terminalMinor S c E)) j).RegularAt z
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      exact ⟨regularAt_terminalMinor S c E z hz.1, regularAt_terminalMinor S c E z hz.1⟩
    · simp only [Fin.snoc_castSucc]
      exact E.margin_regular z hz.1 i

end Charts

/-- The maximal-minor chart of a matching word for one selection of unknown columns. -/
def wordMinorChart (W : WordMatchingSystem)
    (c : Fin (W.links + W.auxiliary) ↪ Fin (2 * W.links + W.auxiliary)) : WordMinorChart W where
  system := chartSystem W.system c
  determinant := minorExpression W.system c 0
  equation := rfl
  domain := fun _ => Iff.rfl
  row_regular := chartSystem_rowRegular W.system c (by omega)
  terminal := chartTerminal W.system c W.terminal

end Hilbert16.MatchingSystems
