import Mathlib.Analysis.Calculus.Deriv.Slope
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.DefinablePolynomialPullback
import Hilbert16.Preparation.DerivativeDefinabilityStatement
import Hilbert16.Preparation.Statements
/-!
# Definability of directional derivatives

Scalar derivatives of globally subanalytic functions are described by their
real epsilon-delta slope relations.
-/

namespace Hilbert16.Preparation

open Set Filter
open scoped Topology

/-- Subtraction of definable scalar functions preserves definability. -/
theorem GloballySubanalyticOn.sub {n : ℕ} {B : Set (Space n)}
    {f g : Space n → ℝ} (hf : GloballySubanalyticOn B f)
    (hg : GloballySubanalyticOn B g) (hB : GloballySubanalytic B) :
    GloballySubanalyticOn B (fun x => f x - g x) := by
  let F : Fin 2 → Space n → ℝ := fun i => if i = 0 then f else g
  have hF (i : Fin 2) : GloballySubanalyticOn B (F i) := by
    by_cases hi : i = 0
    · simpa [F, hi] using hf
    · simpa [F, hi] using hg
  apply (GloballySubanalyticOn.polynomialCombination hB F hF
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2))).congr
  intro x _
  change MvPolynomial.eval (fun i => F i x)
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2)) = f x - g x
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X]
  simp [F]

/-- The strict positivity locus of a definable scalar function is definable. -/
theorem GloballySubanalyticOn.positive {n : ℕ} {B : Set (Space n)}
    {f : Space n → ℝ} (hf : GloballySubanalyticOn B f) :
    GloballySubanalytic {x | x ∈ B ∧ 0 < f x} := by
  have hpos : GloballySubanalytic {z : Space (n + 1) | 0 < z (Fin.last n)} := by
    simpa only [map_zero, MvPolynomial.eval_X] using
      (GloballySubanalytic.polynomial_lt (0 : MvPolynomial (Fin (n + 1)) ℝ)
        (MvPolynomial.X (Fin.last n)))
  have h := GloballySubanalytic.projection (hf.inter hpos)
  convert h using 1
  ext x
  simp [Fin.init_snoc, Fin.snoc_last]

/-- The scalar epsilon-delta slope relation is equivalent to `HasDerivAt`. -/
private theorem hasDerivAt_iff_crossEpsilonDelta {g : ℝ → ℝ} {a : ℝ} :
    HasDerivAt g a 0 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ t, t ≠ 0 → |t| < δ →
        (g t - g 0 - t * a) ^ 2 < (ε * t) ^ 2 := by
  have hcross (ε t : ℝ) (hε : 0 < ε) (ht : t ≠ 0) :
      dist (slope g 0 t) a < ε ↔
        (g t - g 0 - t * a) ^ 2 < (ε * t) ^ 2 := by
    have hratio : slope g 0 t - a = (g t - g 0 - t * a) / t := by
      rw [slope_def_field]
      simp only [sub_zero]
      field_simp [ht]
    have htpos : 0 < |t| := abs_pos.mpr ht
    have hbound : 0 < ε * |t| := mul_pos hε htpos
    have hsquare : (ε * |t|) ^ 2 = (ε * t) ^ 2 := by simp [mul_pow]
    rw [Real.dist_eq, hratio, abs_div, div_lt_iff₀ htpos, ← hsquare]
    have hsquare' : |g t - g 0 - t * a| < ε * |t| ↔
        (g t - g 0 - t * a) ^ 2 < (ε * |t|) ^ 2 := by
      have h := sq_lt_sq (a := g t - g 0 - t * a) (b := ε * |t|)
      simpa [abs_of_pos hbound] using h.symm
    exact hsquare'
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro t ht hdist
    have htne : t ≠ 0 := by simpa using ht
    have hnorm : |t| < δ := by simpa [Real.dist_eq] using hdist
    exact (hcross ε t hε htne).mp (hbound ht (by simpa [Real.dist_eq] using hnorm))
  · intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro t ht hdist
    have htne : t ≠ 0 := by simpa using ht
    have hnorm : |t| < δ := by simpa [Real.dist_eq] using hdist
    exact (hcross ε t hε htne).mpr (hbound t htne hnorm)

private def directionalDerivativeRelation {n : ℕ} (f : Space n → ℝ)
    (v : Space n) (z : Space (n + 1)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≠ 0 → |t| < δ →
    (f (Fin.init z + t • v) - f (Fin.init z) - t * z (Fin.last n)) ^ 2 <
      (ε * t) ^ 2

private theorem directionalDerivativeRelation_iff_hasDerivAt {n : ℕ}
    (f : Space n → ℝ) (v : Space n) (z : Space (n + 1)) :
    directionalDerivativeRelation f v z ↔
      HasDerivAt (fun t : ℝ => f (Fin.init z + t • v)) (z (Fin.last n)) 0 := by
  simpa [directionalDerivativeRelation] using
    (hasDerivAt_iff_crossEpsilonDelta
      (g := fun t : ℝ => f (Fin.init z + t • v))
      (a := z (Fin.last n))).symm

private theorem interval_iff_abs_lt (δ t : ℝ) :
    (0 < δ - t ∧ 0 < δ + t) ↔ |t| < δ := by
  rw [abs_lt]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

private theorem directionalDerivativeRelation_definable {n : ℕ}
    (f : Space n → ℝ) (v : Space n)
    (hf : GloballySubanalyticOn univ f) :
    GloballySubanalytic {z : Space (n + 1) | directionalDerivativeRelation f v z} := by
  let d : ℕ := n + 4
  let xIndex : Fin n → Fin d := fun i => i.castSucc.castSucc.castSucc.castSucc
  let yIndex : Fin d := (Fin.last n).castSucc.castSucc.castSucc
  let epsilonIndex : Fin d := (Fin.last (n + 1)).castSucc.castSucc
  let deltaIndex : Fin d := (Fin.last (n + 2)).castSucc
  let tIndex : Fin d := Fin.last (n + 3)
  let lineIndex : Fin (n + 1) → Fin d := Fin.snoc xIndex tIndex
  let lineInput (u : Space (n + 1)) : Space n :=
    fun i => u i.castSucc + u (Fin.last n) • v i
  have hline : GloballySubanalyticOn univ (fun u : Space (n + 1) => f (lineInput u)) := by
    let p : Fin n → MvPolynomial (Fin (n + 1)) ℝ := fun i =>
      MvPolynomial.X i.castSucc +
        MvPolynomial.X (Fin.last n) * MvPolynomial.C (v i)
    simpa [GloballySubanalyticOn, lineInput, p, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      smul_eq_mul] using hf.polynomialPreimage p
  let fAtZero : Space d → ℝ := fun w => f (w ∘ xIndex)
  let fAtIncrement : Space d → ℝ := fun w => f (lineInput (w ∘ lineIndex))
  have hAtZero : GloballySubanalyticOn univ fAtZero := by
    simpa [GloballySubanalyticOn, fAtZero, Function.comp_def] using
      hf.coordinatePreimage xIndex
  have hAtIncrement : GloballySubanalyticOn univ fAtIncrement := by
    simpa [GloballySubanalyticOn, fAtIncrement, Function.comp_def] using
      hline.coordinatePreimage lineIndex
  have hUniv : GloballySubanalytic (Set.univ : Set (Space d)) :=
    GloballySubanalytic.univ
  let epsilonFun : Space d → ℝ := fun w => w epsilonIndex
  let deltaFun : Space d → ℝ := fun w => w deltaIndex
  let tFun : Space d → ℝ := fun w => w tIndex
  let candidateFun : Space d → ℝ := fun w => w yIndex
  have hEpsilon : GloballySubanalyticOn univ epsilonFun :=
    GloballySubanalyticOn.coordinate hUniv epsilonIndex
  have hDelta : GloballySubanalyticOn univ deltaFun :=
    GloballySubanalyticOn.coordinate hUniv deltaIndex
  have hT : GloballySubanalyticOn univ tFun :=
    GloballySubanalyticOn.coordinate hUniv tIndex
  have hCandidate : GloballySubanalyticOn univ candidateFun :=
    GloballySubanalyticOn.coordinate hUniv yIndex
  let error : Space d → ℝ := fun w =>
    fAtIncrement w - fAtZero w - tFun w * candidateFun w
  have hError : GloballySubanalyticOn univ error := by
    change GloballySubanalyticOn univ
      (fun w => fAtIncrement w - fAtZero w - tFun w * candidateFun w)
    exact ((hAtIncrement.sub hAtZero hUniv).sub
      (hT.mul hCandidate hUniv) hUniv)
  let errorSquare : Space d → ℝ := fun w => (error w) ^ 2
  have hErrorSquare : GloballySubanalyticOn univ errorSquare := by
    have h := hError.mul hError hUniv
    simpa [errorSquare, pow_two] using h
  let scale : Space d → ℝ := fun w => epsilonFun w * tFun w
  have hScale : GloballySubanalyticOn univ scale := by
    change GloballySubanalyticOn univ (fun w => epsilonFun w * tFun w)
    exact hEpsilon.mul hT hUniv
  let scaleSquare : Space d → ℝ := fun w => (scale w) ^ 2
  have hScaleSquare : GloballySubanalyticOn univ scaleSquare := by
    have h := hScale.mul hScale hUniv
    simpa [scaleSquare, pow_two] using h
  let margin : Space d → ℝ := fun w => scaleSquare w - errorSquare w
  have hMargin : GloballySubanalyticOn univ margin := by
    change GloballySubanalyticOn univ (fun w => scaleSquare w - errorSquare w)
    exact hScaleSquare.sub hErrorSquare hUniv
  have hClose : GloballySubanalytic
      {w : Space d | errorSquare w < scaleSquare w} := by
    simpa [margin, sub_pos] using hMargin.positive
  let deltaMinusT : Space d → ℝ := fun w => deltaFun w - tFun w
  let deltaPlusT : Space d → ℝ := fun w => deltaFun w + tFun w
  have hDeltaMinusT : GloballySubanalyticOn univ deltaMinusT := by
    change GloballySubanalyticOn univ (fun w => deltaFun w - tFun w)
    exact hDelta.sub hT hUniv
  have hDeltaPlusT : GloballySubanalyticOn univ deltaPlusT := by
    change GloballySubanalyticOn univ (fun w => deltaFun w + tFun w)
    exact hDelta.add hT hUniv
  have hNear : GloballySubanalytic
      {w : Space d | 0 < deltaMinusT w ∧ 0 < deltaPlusT w} := by
    convert hDeltaMinusT.positive.inter hDeltaPlusT.positive using 1
    ext w
    simp [deltaMinusT, deltaPlusT, sub_pos]
  have hZeroT : GloballySubanalytic {w : Space d | tFun w = 0} := by
    simpa [tFun] using hT.eq_const 0
  have hNonzeroT : GloballySubanalytic {w : Space d | tFun w ≠ 0} := by
    convert hZeroT.compl using 1
    ext w
    simp [tFun]
  have hApplicable : GloballySubanalytic
      {w : Space d | tFun w ≠ 0 ∧ 0 < deltaMinusT w ∧ 0 < deltaPlusT w} := by
    convert hNonzeroT.inter hNear using 1
    ext w
    simp
  have hPositiveDelta : GloballySubanalytic {w : Space d | 0 < deltaFun w} := by
    simpa [deltaFun] using hDelta.positive
  let applicableSet : Set (Space d) :=
    {w | tFun w ≠ 0 ∧ 0 < deltaMinusT w ∧ 0 < deltaPlusT w}
  let closeSet : Set (Space d) := {w | errorSquare w < scaleSquare w}
  let goodSet : Set (Space d) :=
    {w | 0 < deltaFun w} ∩ (applicableSetᶜ ∪ closeSet)
  have hGood : GloballySubanalytic goodSet := by
    exact hPositiveDelta.inter (hApplicable.compl.union hClose)
  have hForallT : GloballySubanalytic
      {b : Space (n + 3) | ∀ t : Space 1, Fin.append b t ∈ goodSet} := by
    exact GloballySubanalytic.forall_block (n := n + 3) (m := 1) hGood
  let existsDeltaSet : Set (Space (n + 2)) :=
    {b | ∃ δ : Space 1, Fin.append b δ ∈
      {u : Space (n + 3) | ∀ t : Space 1, Fin.append u t ∈ goodSet}}
  have hExistsDelta : GloballySubanalytic existsDeltaSet := by
    exact hForallT.exists_block (n := n + 2) (m := 1)
  let epsilonPositiveSet : Set (Space (n + 2)) :=
    {u | 0 < u (Fin.last (n + 1))}
  have hEpsilonPositive : GloballySubanalytic epsilonPositiveSet := by
    simpa only [map_zero, MvPolynomial.eval_X] using
      (GloballySubanalytic.polynomial_lt (0 : MvPolynomial (Fin (n + 2)) ℝ)
        (MvPolynomial.X (Fin.last (n + 1))))
  let epsilonDeltaSet : Set (Space (n + 2)) := epsilonPositiveSetᶜ ∪ existsDeltaSet
  have hEpsilonDelta : GloballySubanalytic epsilonDeltaSet := by
    exact hEpsilonPositive.compl.union hExistsDelta
  have hGenerated : GloballySubanalytic
      {z : Space (n + 1) | ∀ ε : Space 1, Fin.append z ε ∈ epsilonDeltaSet} := by
    exact GloballySubanalytic.forall_block (n := n + 1) (m := 1) hEpsilonDelta
  have hRelation : GloballySubanalytic
      {z : Space (n + 1) | directionalDerivativeRelation f v z} := by
    convert hGenerated using 1
    ext z
    change directionalDerivativeRelation f v z ↔
      (∀ ε : Space 1, Fin.append z ε ∈ epsilonDeltaSet)
    symm
    constructor
    · intro hz ε hε
      let epsilonTuple : Space 1 := fun _ => ε
      have he := hz epsilonTuple
      change Fin.append z epsilonTuple ∈ epsilonPositiveSetᶜ ∪ existsDeltaSet at he
      rcases Set.mem_or_mem_of_mem_union he with hnonpositive | hdelta
      · have hnonpositive' : ¬ 0 < epsilonTuple 0 := by
          simpa [epsilonPositiveSet, Fin.append_right_eq_snoc] using hnonpositive
        exact False.elim (hnonpositive' (by simpa [epsilonTuple] using hε))
      · change ∃ delta : Space 1, Fin.append (Fin.append z epsilonTuple) delta ∈
          {b : Space (n + 3) | ∀ t : Space 1, Fin.append b t ∈ goodSet} at hdelta
        rcases hdelta with ⟨delta, hdelta⟩
        change ∀ t : Space 1,
          Fin.append (Fin.append (Fin.append z epsilonTuple) delta) t ∈ goodSet at hdelta
        let zeroTuple : Space 1 := fun _ => 0
        let w0 : Space d := Fin.snoc (Fin.snoc (Fin.snoc z (epsilonTuple 0))
          (delta 0)) 0
        have hgood0 : w0 ∈ goodSet := by
          simpa [w0, zeroTuple, epsilonTuple, Fin.append_right_eq_snoc] using
            hdelta zeroTuple
        change (0 < deltaFun w0) ∧ _ at hgood0
        have hdeltaPositive : 0 < delta 0 := by
          simpa [w0, deltaFun, deltaIndex, Fin.snoc_last,
            Fin.snoc_castSucc] using hgood0.1
        refine ⟨delta 0, hdeltaPositive, ?_⟩
        intro t htne htδ
        let tTuple : Space 1 := fun _ => t
        let w : Space d := Fin.snoc (Fin.snoc (Fin.snoc z (epsilonTuple 0))
          (delta 0)) t
        have hgood : w ∈ goodSet := by
          simpa [w, tTuple, epsilonTuple, Fin.append_right_eq_snoc] using
            hdelta tTuple
        change (0 < deltaFun w) ∧ (w ∉ applicableSet ∨ w ∈ closeSet) at hgood
        have hnear : 0 < delta 0 - t ∧ 0 < delta 0 + t :=
          (interval_iff_abs_lt (delta 0) t).mpr htδ
        rcases hgood.2 with houtside | hclose
        · have hinside : w ∈ applicableSet := by
            change tFun w ≠ 0 ∧ 0 < deltaMinusT w ∧ 0 < deltaPlusT w
            refine ⟨?_, ?_⟩
            · simpa [tFun, tIndex, w, Fin.snoc_last,
                Fin.snoc_castSucc] using htne
            · simpa [deltaMinusT, deltaPlusT, deltaFun, tFun, deltaIndex,
                tIndex, w, Fin.snoc_last,
                Fin.snoc_castSucc] using hnear
          exact False.elim (houtside hinside)
        · change errorSquare w < scaleSquare w at hclose
          have hlineEq :
              (fun i : Fin n => z i.castSucc + t * v i) = Fin.init z + t • v := by
            funext i
            simp [Fin.init, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hinitEq : (fun i : Fin n => z i.castSucc) = Fin.init z := rfl
          simpa [closeSet, errorSquare, scaleSquare, error, scale,
            fAtIncrement, fAtZero, epsilonFun, candidateFun, tFun,
            lineInput, xIndex, yIndex, epsilonIndex, epsilonTuple, hlineEq, hinitEq,
            deltaIndex, tIndex, lineIndex, Fin.comp_snoc,
            w, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_def,
            Fin.init, Pi.smul_apply, smul_eq_mul] using hclose
    · intro hz epsilonTuple
      have hepsilonTuple : epsilonTuple = fun _ => epsilonTuple 0 := by
        funext i
        have hi : i = 0 := Fin.eq_zero i
        subst i
        rfl
      rw [hepsilonTuple]
      let ε : ℝ := epsilonTuple 0
      by_cases hε : 0 < ε
      · obtain ⟨δ, hδ, hbound⟩ := hz ε hε
        apply Set.mem_union_right _
        refine ⟨(fun _ : Fin 1 => δ), ?_⟩
        intro tTuple
        let w : Space d := Fin.snoc (Fin.snoc (Fin.snoc z ε) δ) (tTuple 0)
        have hδw : 0 < deltaFun w := by
          simpa [w, deltaFun, deltaIndex, Fin.snoc_last,
            Fin.snoc_castSucc] using hδ
        have hsecond : w ∉ applicableSet ∨ w ∈ closeSet := by
          by_cases happlicable : tTuple 0 ≠ 0 ∧ |tTuple 0| < δ
          · right
            have hcross := hbound (tTuple 0) happlicable.1 happlicable.2
            have hlineEq :
                (fun i : Fin n => z i.castSucc + tTuple 0 * v i) =
                  Fin.init z + tTuple 0 • v := by
              funext i
              simp [Fin.init, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hinitEq : (fun i : Fin n => z i.castSucc) = Fin.init z := rfl
            have hcross' : errorSquare w < scaleSquare w := by
              simpa [w, closeSet, errorSquare, scaleSquare, error, scale,
              fAtIncrement, fAtZero, epsilonFun, candidateFun, tFun,
              lineInput, xIndex, yIndex, epsilonIndex, hlineEq, hinitEq,
              deltaIndex, tIndex, lineIndex, Fin.comp_snoc, Fin.snoc_last,
              Fin.snoc_castSucc, Function.comp_def, Fin.init,
              Pi.smul_apply, smul_eq_mul] using hcross
            exact hcross'
          · left
            intro hmem
            have hmem' : tTuple 0 ≠ 0 ∧
                0 < δ - tTuple 0 ∧ 0 < δ + tTuple 0 := by
              simpa [applicableSet, deltaMinusT, deltaPlusT, deltaFun, tFun,
                deltaIndex, tIndex, w, Fin.snoc_last,
                Fin.snoc_castSucc] using hmem
            exact happlicable ⟨hmem'.1,
              (interval_iff_abs_lt δ (tTuple 0)).mp ⟨hmem'.2.1, hmem'.2.2⟩⟩
        have hgood : w ∈ goodSet := by
          change (0 < deltaFun w) ∧ (w ∉ applicableSet ∨ w ∈ closeSet)
          exact ⟨hδw, hsecond⟩
        simpa [w, Fin.append_right_eq_snoc] using hgood
      · apply Set.mem_union_left _
        change ¬ Fin.append z (fun _ : Fin 1 => ε) ∈ epsilonPositiveSet
        simpa [epsilonPositiveSet, Fin.append_right_eq_snoc, Fin.snoc_last] using hε
  exact hRelation
  

theorem definable_directional_derivatives_proof : DefinableDirectionalDerivatives := by
  intro n f hf v
  let relationSet : Set (Space (n + 1)) :=
    {z | directionalDerivativeRelation f v z}
  have hRelation : GloballySubanalytic relationSet := by
    exact directionalDerivativeRelation_definable f v hf
  let projectedExistenceSet : Set (Space n) :=
    {x | ∃ y : Space 1, Fin.append x y ∈ relationSet}
  have hProjectedExistence : GloballySubanalytic projectedExistenceSet := by
    exact hRelation.exists_block (n := n) (m := 1)
  let derivativeExistenceSet : Set (Space n) :=
    {x | ∃ a : ℝ, Fin.snoc x a ∈ relationSet}
  have hDerivativeExistence : GloballySubanalytic derivativeExistenceSet := by
    convert hProjectedExistence using 1
    ext x
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨(fun _ : Fin 1 => a), ?_⟩
      simpa only [Fin.append_right_eq_snoc] using ha
    · rintro ⟨y, hy⟩
      refine ⟨y 0, ?_⟩
      simpa only [Fin.append_right_eq_snoc] using hy
  let zeroSet : Set (Space (n + 1)) := {z | z (Fin.last n) = 0}
  have hZero : GloballySubanalytic zeroSet := by
    simpa [zeroSet] using
      (GloballySubanalytic.polynomial_eq
        (MvPolynomial.X (Fin.last n)) (MvPolynomial.C (0 : ℝ)))
  let existenceLiftSet : Set (Space (n + 1)) :=
    {z | Fin.init z ∈ derivativeExistenceSet}
  have hExistenceLift : GloballySubanalytic existenceLiftSet := by
    convert hDerivativeExistence.coordinatePreimage Fin.castSucc using 1
    ext z
    rfl
  let totalGraphSet : Set (Space (n + 1)) :=
    relationSet ∪ (zeroSet ∩ existenceLiftSetᶜ)
  have hTotalGraph : GloballySubanalytic totalGraphSet :=
    hRelation.union (hZero.inter hExistenceLift.compl)
  have hRelationAt (z : Space (n + 1)) : z ∈ relationSet ↔
      HasDerivAt (fun t : ℝ => f (Fin.init z + t • v)) (z (Fin.last n)) 0 := by
    simpa [relationSet] using directionalDerivativeRelation_iff_hasDerivAt f v z
  have hExistenceAt (x : Space n) : x ∈ derivativeExistenceSet ↔
      ∃ a : ℝ, HasDerivAt (fun t : ℝ => f (x + t • v)) a 0 := by
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      simpa [Fin.init_snoc, Fin.snoc_last] using
        (hRelationAt (Fin.snoc x a)).mp ha
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      apply (hRelationAt (Fin.snoc x a)).mpr
      simpa [Fin.init_snoc, Fin.snoc_last] using ha
  let directionalDerivative : Space n → ℝ := fun x =>
    deriv (fun t : ℝ => f (x + t • v)) 0
  let derivativeGraph : Set (Space (n + 1)) :=
    {z | z (Fin.last n) = directionalDerivative (Fin.init z)}
  have hDerivativeGraph : GloballySubanalytic derivativeGraph := by
    convert hTotalGraph using 1
    ext z
    change z (Fin.last n) =
        deriv (fun t : ℝ => f (Fin.init z + t • v)) 0 ↔
      (z ∈ relationSet ∨ z ∈ zeroSet ∧ z ∈ existenceLiftSetᶜ)
    have hRel := hRelationAt z
    have hExist : z ∈ existenceLiftSet ↔
        ∃ a : ℝ, HasDerivAt (fun t : ℝ => f (Fin.init z + t • v)) a 0 := by
      simpa [existenceLiftSet] using hExistenceAt (Fin.init z)
    constructor
    · intro hderiv
      by_cases hd : DifferentiableAt ℝ (fun t : ℝ => f (Fin.init z + t • v)) 0
      · left
        apply hRel.mpr
        rw [hderiv]
        exact hd.hasDerivAt
      · right
        constructor
        · change z (Fin.last n) = 0
          rw [hderiv]
          exact deriv_zero_of_not_differentiableAt hd
        · intro hex
          obtain ⟨a, ha⟩ := hExist.mp hex
          exact hd ha.differentiableAt
    · rintro (hrel | ⟨hzero, hnoexist⟩)
      · exact (hRel.mp hrel).deriv.symm
      · have hnd :
            ¬ DifferentiableAt ℝ (fun t : ℝ => f (Fin.init z + t • v)) 0 := by
          intro hd
          apply hnoexist
          apply hExist.mpr
          exact ⟨deriv (fun t : ℝ => f (Fin.init z + t • v)) 0,
            hd.hasDerivAt⟩
        have hzero' : z (Fin.last n) = 0 := by simpa [zeroSet] using hzero
        rw [hzero', deriv_zero_of_not_differentiableAt hnd]
  change GloballySubanalyticOn univ directionalDerivative
  simpa [GloballySubanalyticOn, directionalDerivative, Set.mem_univ] using
    hDerivativeGraph

#print axioms Hilbert16.Preparation.definable_directional_derivatives_proof

end Hilbert16.Preparation
