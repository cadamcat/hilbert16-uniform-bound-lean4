import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallBoundedInner
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedPrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FamilyTransition
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.JetsOfBall
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterBall
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.PrefactorOrdBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.ShiftNorm
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TermCoverage
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.WithRoom
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.Retest.PrefixSupport
/-! # The later transition jets after the outer order for an ordinary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

theorem later_term_scalar {x1 x2 Ko nu Cst Mk card W Kf em ρ cut Rj r sw L B : ℝ} {N : ℕ}
    (hx1 : 0 ≤ x1) (hKo : x1 ≤ Ko) (hx20 : 0 ≤ x2) (hx2 : x2 ≤ Real.exp (nu * (r / sw + 1)))
    (hCst : 0 ≤ Cst) (hMk : 0 ≤ Mk) (hcard : 0 ≤ card)
    (hW : W = Kf * Real.exp (em * (r / sw + 1))) (hKf : 0 ≤ Kf) (hρ : 0 < ρ)
    (hcut0 : 0 ≤ cut) (hRj : r - 1 ≤ Rj) (hL : L = nu + em * N)
    (hsw : 0 < sw) (hLsw : 4 * L ≤ sw) (hcut : B + 1 ≤ cut) (hr : 0 ≤ r) :
    x1 * x2 * (Cst * Mk * (W / ρ) ^ N * card) * Real.exp (-(cut * Rj)) ≤
      (Ko * Cst * Mk * card * (Kf / ρ) ^ N * Real.exp (L + cut)) * Real.exp (-((B + 1 / 2) * r)) := by
  have hWρ : (W / ρ) ^ N = (Kf / ρ) ^ N * Real.exp (N * em * (r / sw + 1)) := by
    rw [hW, mul_div_right_comm, mul_pow, ← Real.exp_nat_mul]; ring_nf
  have h4 : Real.exp (-(cut * Rj)) ≤ Real.exp (-(cut * (r - 1))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hKρ : 0 ≤ (Kf / ρ) ^ N := pow_nonneg (div_nonneg hKf hρ.le) N
  have hKo0 : 0 ≤ Ko := hx1.trans hKo
  calc x1 * x2 * (Cst * Mk * (W / ρ) ^ N * card) * Real.exp (-(cut * Rj))
      ≤ Ko * Real.exp (nu * (r / sw + 1)) * (Cst * Mk * (W / ρ) ^ N * card) *
          Real.exp (-(cut * (r - 1))) := by
        have hA : 0 ≤ Cst * Mk * (W / ρ) ^ N * card := by rw [hWρ]; positivity
        have h12 : x1 * x2 ≤ Ko * Real.exp (nu * (r / sw + 1)) := mul_le_mul hKo hx2 hx20 hKo0
        have h123 : x1 * x2 * (Cst * Mk * (W / ρ) ^ N * card) ≤
            Ko * Real.exp (nu * (r / sw + 1)) * (Cst * Mk * (W / ρ) ^ N * card) :=
          mul_le_mul_of_nonneg_right h12 hA
        exact mul_le_mul h123 h4 (Real.exp_pos _).le (by positivity)
    _ = (Ko * Cst * Mk * card * (Kf / ρ) ^ N) *
          Real.exp (nu * (r / sw + 1) + N * em * (r / sw + 1) - cut * (r - 1)) := by
        rw [hWρ, Real.exp_sub, Real.exp_add, Real.exp_neg]; field_simp
    _ ≤ (Ko * Cst * Mk * card * (Kf / ρ) ^ N) * (Real.exp (L + cut) * Real.exp (-((B + 1 / 2) * r))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hLr : L * (r / sw) ≤ r / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ hsw (by norm_num)]; nlinarith
        have hcr : (B + 1) * r ≤ cut * r := mul_le_mul_of_nonneg_right hcut hr
        have he : nu * (r / sw + 1) + N * em * (r / sw + 1) - cut * (r - 1) =
            L * (r / sw) + L + cut - cut * r := by rw [hL]; ring
        rw [he]; nlinarith
    _ = (Ko * Cst * Mk * card * (Kf / ρ) ^ N * Real.exp (L + cut)) * Real.exp (-((B + 1 / 2) * r)) := by
        ring

theorem later_shift_succ_neg_le (ν R : Fin m → ℝ) (j : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hR : ∀ l : Fin m, j < l.val → |R l| ≤ c) :
    -(∑ l : Fin m, if j + 1 ≤ l.val then ν l * R l else 0) ≤ (∑ l : Fin m, |ν l|) * c := by
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs with h
  · have h1 := hR l (by omega)
    have h2 : -(ν l * R l) ≤ |ν l| * |R l| := by rw [← abs_mul]; exact neg_le_abs _
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  · rw [neg_zero]; exact mul_nonneg (abs_nonneg _) hc

theorem additiveGeomMidRoom_subset_wideRoom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n} (hy : y ∈ additiveGeomMidRoom hmodel X G) :
    y ∈ additiveGeomWideRoom hmodel X G := by
  obtain ⟨h1, h2, h3, h4⟩ := hy
  have hρ := additiveOrdRadius_pos X G
  refine ⟨Metric.ball_subset_ball (by linarith) h1, lt_of_le_of_lt h2 (by norm_num),
    lt_of_le_of_lt h3 (by norm_num), ?_⟩
  rw [mem_ball_zero_iff]
  have := X.radius_positive
  linarith

theorem presentation_pointAt_succ_sub {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ)
    (x : ComplexSpace (n + k)) (t : Fin P.count) :
    (P.pointAt j x).1 t - (P.pointAt (j + 1) x).1 t =
      if flagFirstIndex (P.exponent t) = j then P.argument t x else 0 := by
  classical
  simp only [FlagPresentation.pointAt]
  have hE : ∀ i, P.Early i t ↔ flagFirstIndex (P.exponent t) < i := fun _ => Iff.rfl
  by_cases h1 : P.Early j t
  · have h1' : P.Early (j + 1) t := (hE _).mpr (by have := (hE j).mp h1; omega)
    have h3 : ¬ flagFirstIndex (P.exponent t) = j := by have := (hE j).mp h1; omega
    rw [if_pos h1, if_pos h1', if_neg h3]; ring
  · by_cases h2 : flagFirstIndex (P.exponent t) = j
    · have h1' : P.Early (j + 1) t := (hE _).mpr (by omega)
      rw [if_neg h1, if_pos h1', if_pos h2]; ring
    · have h0 : ¬ flagFirstIndex (P.exponent t) < j := fun h => h1 ((hE j).mpr h)
      have h1' : ¬ P.Early (j + 1) t := fun h => by
        have := (hE _).mp h; omega
      rw [if_neg h1, if_neg h1', if_neg h2]; ring

/-- The loss of one prefactor term with shift `ν` in the transition at the band of `t` with cutoff
`cut`: the mass of the shift (the later scales it carries) plus the exponent mass times the Cauchy
count `matchDegree + transitionDegree + 1` of its extraction label `α − ν|_j`. -/
def laterTermLoss (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (t : TransitionRequest m) (cut : ℝ) (ν : Space m) : ℝ :=
  (∑ l : Fin m, |ν l|) + additivePrefixExponentMass hmodel X G *
    (((additiveGeomPresentation hmodel X G).matchDegree t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le ν) : ℝ) +
      ((additiveGeomPresentation hmodel X G).transitionDegree t.band.val t.band.isLt
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le ν) (cut - ν t.band) : ℝ) + 1)

set_option maxHeartbeats 16000000 in
/-- Later transition jets after `σ(i)` for an ordinary inner clock, given that the side weight of the
plan pays the later coordinates of the prefactor shifts and the Cauchy counts of the terms.
Source: `06-additive.tex:1385–1434`; `07-regular.tex:478–509,535–557`. -/
theorem later_jets_O2O2_of_sideWeight (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hT : T.Covers (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (hlast : t.band.val + 1 < m) (hj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val)
    (hsw : ∀ e ∈ boundedTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
      4 * laterTermLoss hmodel X G t
          ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).cutoff
          (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2) ≤
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set P := additiveGeomPresentation hmodel X G with hPdef
  have hWopen : IsOpen (additiveGeomWideRoom hmodel X G) :=
    isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)
  set P' := presentationWithRoom P (additiveGeomWideRoom hmodel X G) hWopen with hP'def
  have hcount : 0 < P'.count := by show 0 < 5 + 6 * m; omega
  set n' := additiveCharge hmodel G t.prefixValues with hn'
  set S := boundedTermIndex X word t.sign n' with hS
  set νf : (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)) → Space m :=
    fun e => boundedPrefactorShift hmodel X G n' e.1.1 e.2 with hνf
  set tr := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht
    with htr
  set cut := tr.cutoff with hcutdef
  have hcut_eq : cut = max 0 t.budget + 1 := rfl
  have hcut0 : 0 ≤ cut := by rw [hcut_eq]; have := le_max_left 0 t.budget; linarith
  have hcutB : t.budget + 1 ≤ cut := by rw [hcut_eq]; have := le_max_right 0 t.budget; linarith
  set Bf : (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)) → ℕ := fun e =>
    matchesBoundAux P t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) t.band.val + 1 with hBf
  set kf : (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)) →
      (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ := fun e =>
    additiveBoundedInner hmodel X G word t.sign n' e.1 (logChoiceUnitCount e.2) (Bf e) with hkf
  -- the family constants
  obtain ⟨Cst, hCst0, hfam⟩ := paramExtract_family_transition P' hcount t.band.val t.band.isLt
    t.prefixValues cut S νf
  -- the kernel and prefactor bounds
  have hkb : ∀ e : (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)), ∃ Mk ck : ℝ, 0 ≤ Mk ∧ 0 ≤ ck ∧
      ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n), (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
        ‖kf e y‖ ≤ Mk * (1 + ‖y.1‖) ^ ck := fun e =>
    exists_additiveBoundedInner_bound hmodel X G hc word t.sign n' e.1 (logChoiceUnitCount e.2) (Bf e)
  choose Mk ck hMk0 hck0 hkbd using hkb
  have hob : ∀ e : (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)), ∃ Ko : ℝ, 0 ≤ Ko ∧
      ∀ w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G),
        ‖boundedPrefactorOrd hmodel X G n' e.1.1 e.2 w‖ ≤ Ko := fun e =>
    (prefactorOrd_bounds hmodel X G n').1 e.1.1 e.1.2 e.2
  choose Ko hKo0 hKo using hob
  -- the balls of the fringe
  obtain ⟨ρ, Kf, Cp, Pw, H₀, hρ, hρ1, hKf1, hH₀, hball⟩ :=
    additive_laterFringe_ball hmodel X G word R' T hrooms t.sign t.band hlast 1 1 one_pos
  set em := additivePrefixExponentMass hmodel X G with hemdef
  have hem0 : 0 ≤ em := additivePrefixExponentMass_nonneg hmodel X G
  set Nf : (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)) → ℕ := fun e =>
    P'.matchDegree t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) +
      P'.transitionDegree t.band.val t.band.isLt
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))
        (cut - νf e ⟨t.band.val, t.band.isLt⟩) + 1 with hNf
  set cardf : (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)) → ℝ := fun e =>
    ((P'.droppedPairs t.band.val t.band.isLt
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))
        (cut - νf e ⟨t.band.val, t.band.isLt⟩)
        (P'.transitionDegree t.band.val t.band.isLt
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))
          (cut - νf e ⟨t.band.val, t.band.isLt⟩))).card : ℝ) with hcardf
  set Lf : (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)) → ℝ := fun e =>
    laterTermLoss hmodel X G t cut (νf e) with hLf
  set Mk' : (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)) → ℝ := fun e =>
    Mk e * (1 + (Kf + 2)) ^ ck e with hMk'
  set A : ℝ := ∑ e ∈ S, Ko e * Cst e * Mk' e * cardf e * (Kf / ρ) ^ (Nf e) * Real.exp (Lf e + cut)
    with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun e _ => by
    have := hKo0 e; have := hCst0 e; have := hMk0 e
    have : 0 ≤ Mk' e := by rw [hMk']; positivity
    have : 0 ≤ cardf e := by rw [hcardf]; positivity
    have : 0 ≤ (Kf / ρ) ^ (Nf e) := pow_nonneg (div_nonneg (by linarith) hρ.le) _
    positivity
  refine later_jets_of_ball_bounds hmodel X G word R' T t
    (additiveTransitionFun hmodel X G word t tr.terms) H₀ hH₀ A (max Cp 0) (1 / 2) Pw hA0
    (le_max_right _ _) (by norm_num) ?_
  intro i' z hz hready
  obtain ⟨hscale, hr1, ρx, hρx, hρx1, hρxC, hy⟩ := hball i' z hz hready
  set r : ℝ := (((T.test i').geometry.determination t.sign t.band).scale t.band z).re with hrdef
  set sw : ℝ := (T.test i').geometry.sideWeight with hswdef
  have hsw0 : 0 < sw := (T.test i').geometry.sideWeight_positive
  have hswmin : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight ≤ sw :=
    (T.test i').side_weight_guard
  have hr0 : 0 ≤ r := by linarith
  set W : ℝ := Kf * Real.exp (em * (r / sw + 1)) with hWdef
  have hW1 : 1 ≤ W := by
    rw [hWdef]
    have : 0 ≤ em * (r / sw + 1) := mul_nonneg hem0 (by positivity)
    exact one_le_mul_of_one_le_of_one_le hKf1 (Real.one_le_exp this)
  -- the transition as a function near the test input
  set g : ComplexSpace (n + k) → ℂ := fun x =>
    (∑ e ∈ S, boundedPrefactorOrd hmodel X G n' e.1.1 e.2 (complexOrdinaryPart x) *
        (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) x *
          paramExtract P (kf e) (fun _ => 0) t.band.val t.band.isLt.le
            (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) x)) -
      ∑ c ∈ tr.terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x
          ⟨t.band.val, t.band.isLt⟩) *
        ∑ e ∈ S, boundedPrefactorOrd hmodel X G n' e.1.1 e.2 (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (νf e) x *
            paramExtract P (kf e) (fun _ => 0) (t.band.val + 1) t.band.isLt
              ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) x) with hgdef
  have hterms : ∀ c ∈ tr.terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues := fun c hc' => ((tr.exact_terms c).mp hc').1
  -- the rooms at the points of the ball
  have hrooms01 : ∀ y ∈ Metric.ball ((T.test i').input z) ρx,
      ((P.pointAt t.band.val y).1, complexOrdinaryPart y) ∈ additiveGeomWideRoom hmodel X G ∧
      ((P.pointAt (t.band.val + 1) y).1, complexOrdinaryPart y) ∈ additiveGeomWideRoom hmodel X G := by
    intro y hyb
    obtain ⟨-, hpoly, hcur, -, -, -⟩ := hy y hyb
    refine ⟨?_, ?_⟩
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly _ rfl fun u => ?_).1
      rw [presentation_pointAt_succ_sub P t.band.val y u]
      split_ifs with hu
      · exact (hcur u hu).trans (by linarith)
      · rw [norm_zero]; exact hρ.le
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly _ rfl fun u => ?_).1
      rw [sub_self, norm_zero]; exact hρ.le
  have hfg : ∀ y ∈ Metric.ball ((T.test i').input z) ρx,
      additiveTransitionFun hmodel X G word t tr.terms y = g y := by
    intro y hyb
    obtain ⟨h0, h1⟩ := hrooms01 y hyb
    exact additiveTransitionFun_O2_family hmodel X G word hc t hband hpres hj hlast tr.terms hterms y h0 h1
  have hUopen : IsOpen {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} :=
    hWopen.preimage (continuous_fst.prodMk continuous_snd.snd)
  have hkan : ∀ e, AnalyticOnNhd ℂ (kf e) {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := fun e =>
    analyticOnNhd_additiveBoundedInner_wideRoom hmodel X G hc word t.sign n' e.1 (logChoiceUnitCount e.2) (Bf e)
  -- analyticity of the transition near the test input
  have hgan : ∀ y ∈ Metric.ball ((T.test i').input z) ρx, AnalyticAt ℂ g y := by
    intro y hyb
    obtain ⟨hy32, -⟩ := hy y hyb
    obtain ⟨h0, h1⟩ := hrooms01 y hyb
    have hρo := additiveOrdRadius_pos X G
    have hgeom : complexOrdinaryPart y ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith) hy32
    have hE : complexOrdinaryPart y ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hgeom).1.1.1.1.1
    have hord : ∀ e : (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)),
        AnalyticAt ℂ (fun x => boundedPrefactorOrd hmodel X G n' e.1.1 e.2 (complexOrdinaryPart x)) y :=
      fun e => analyticAt_comp_of (analyticAt_complexOrdinaryPart_local y)
        (analyticOnNhd_boundedPrefactorOrd hmodel X G n' e.1.1 e.2 _ hgeom)
    have hscl : AnalyticAt ℂ (fun x => flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) y :=
      (analyticAt_pi_iff.mp (analyticAt_flagScales_local (additiveChartExtension G) y hE)) _
    refine AnalyticAt.sub (Finset.analyticAt_fun_sum _ fun e _ => ?_)
      (Finset.analyticAt_fun_sum _ fun c _ => ?_)
    · refine (hord e).mul ((analyticAt_flagShiftFrom_local _ _ _ hE).mul ?_)
      exact analyticAt_paramExtract P (hkan e) _ _ _ hgeom analyticAt_const h0
    · refine (analyticAt_const.mul hscl).cexp.mul (Finset.analyticAt_fun_sum _ fun e _ => ?_)
      refine (hord e).mul ((analyticAt_flagShiftFrom_local _ _ _ hE).mul ?_)
      exact analyticAt_paramExtract P (hkan e) _ _ _ hgeom analyticAt_const h1
  have hfan : AnalyticOnNhd ℂ (additiveTransitionFun hmodel X G word t tr.terms)
      (Metric.ball ((T.test i').input z) ρx) := by
    intro y hyb
    refine (hgan y hyb).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hyb] with y' hy'
    exact (hfg y' hy').symm
  refine ⟨hr0, ρx, hρx, hρx1,
    hρxC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), hfan, ?_⟩
  intro y hyb
  rw [hfg y hyb]
  obtain ⟨hy32, hpoly, hcur, hlat, hRj, hfac, -⟩ := hy y hyb
  have hRj0 : 0 ≤ (flagScales (additiveChartExtension G) y ⟨t.band.val, t.band.isLt⟩).re := by
    have : r - 1 ≤ (flagScales (additiveChartExtension G) y t.band).re := hRj
    change 0 ≤ (flagScales (additiveChartExtension G) y t.band).re; linarith
  -- the shift bound of the late scales
  have hshift_le : ∀ ν : Space m, ‖flagShiftFrom (additiveChartExtension G) (t.band.val + 1) ν y‖ ≤
      Real.exp ((∑ l : Fin m, |ν l|) * (r / sw + 1)) := by
    intro ν
    rw [norm_flagShiftFrom]
    apply Real.exp_le_exp.mpr
    refine later_shift_succ_neg_le ν (fun l => (flagScales (additiveChartExtension G) y l).re) t.band.val
      (r / sw + 1) (by positivity) fun l hl => hlat l (Fin.lt_def.mpr hl)
  have hbound := hfam kf (fun e => boundedPrefactorOrd hmodel X G n' e.1.1 e.2 (complexOrdinaryPart y))
    (fun _ => 0) y (fun _ => {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G})
    (fun e _ => ⟨hUopen, hkan e, fun y' hy' => hy'⟩) tr.terms Mk' ρ W
    (fun c hc' => ((tr.exact_terms c).mp hc').2)
    (fun e he a ha hβ => by
      have hν : exponentOfCoordinates m (νf e) ∈ additivePrefactorShifts hmodel X G word :=
        Set.mem_union_left _ (Set.mem_union_right _
          ⟨t.sign, n', e.1, e.2, (Finset.mem_sigma.mp he).1, rfl⟩)
      exact prefactor_term_coverage hmodel X G word R' t ht (νf e) hν a ha hβ)
    hρ hρ1 hW1
    (fun e _ y' hy'2 hy'd => by
      obtain ⟨hmid, hnorm⟩ := hpoly y' hy'2 hy'd
      refine ⟨additiveGeomMidRoom_subset_wideRoom hmodel X G hmid, ?_⟩
      have h1 := hkbd e (y'.1, (0, y'.2)) hmid
      refine h1.trans ?_
      rw [hMk']
      refine mul_le_mul_of_nonneg_left ?_ (hMk0 e)
      exact Real.rpow_le_rpow (by positivity) (by simp only; linarith) (hck0 e))
    hcur
    (fun u => by
      simp only [FlagPresentation.shifted, norm_mul]
      have h1 := hshift_le (P.exponent u)
      have h2 := hfac u
      have h3 : (∑ l : Fin m, |P.exponent u l|) ≤ em := by
        rw [hemdef, additivePrefixExponentMass]
        have hs : (∑ l : Fin m, |additiveGeomExponent hmodel X G u l|) ≤
            ∑ t' : Fin (5 + 6 * m), ∑ l : Fin m, |additiveGeomExponent hmodel X G t' l| :=
          Finset.single_le_sum (f := fun t' => ∑ l : Fin m, |additiveGeomExponent hmodel X G t' l|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
        have hc' : 0 ≤ ∑ u : Fin m, |chargeBaseShift hmodel G u| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        change (∑ l : Fin m, |additiveGeomExponent hmodel X G u l|) ≤ _
        linarith
      have h4 : Real.exp ((∑ l : Fin m, |P.exponent u l|) * (r / sw + 1)) ≤ Real.exp (em * (r / sw + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h3 (by positivity))
      rw [hWdef, mul_comm Kf]
      exact mul_le_mul (h1.trans h4) h2 (norm_nonneg _) (Real.exp_pos _).le)
    hRj0
  have hpe : ∀ (e : Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)) (j : ℕ) (hj : j ≤ m) (α : Space j),
      paramExtract P' (kf e) (fun _ => 0) j hj α y = paramExtract P (kf e) (fun _ => 0) j hj α y :=
    fun e j hj α => paramExtract_presentationWithRoom P _ hWopen (kf e) (fun _ => 0) j hj α y
  simp only [hpe] at hbound
  refine hbound.trans ?_
  rw [hAdef, Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  have hL : Lf e = (∑ l : Fin m, |νf e l|) + em * ((Nf e : ℕ) : ℝ) := by
    simp only [hLf, hNf, laterTermLoss]
    push_cast
    rfl
  have hMk'0 : 0 ≤ Mk' e := by rw [hMk']; have := hMk0 e; positivity
  have hcard0 : 0 ≤ cardf e := by rw [hcardf]; positivity
  have hRj' : r - 1 ≤ (flagScales (additiveChartExtension G) y ⟨t.band.val, t.band.isLt⟩).re := hRj
  exact later_term_scalar (norm_nonneg _) (hKo e _ hy32) (norm_nonneg _) (hshift_le (νf e))
    (hCst0 e) hMk'0 hcard0 rfl (by linarith) hρ hcut0 hRj' hL hsw0 ((hsw e he).trans hswmin) hcutB hr0

end Hilbert16.AdditiveA
