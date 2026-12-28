import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallFormalInner
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BinFamilyRemCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.ExtractPolydisc
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.InnerLeadLower
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P45Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P45TailKernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.ShiftNorm
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.SideWeightLater
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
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
/-! # The later transition jets at the inner first index for a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The proportional inner cutoff is positive. -/
theorem propInner_pos (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) (n' : ℕ) :
    0 < propInner X word sign n' := by
  classical
  unfold propInner
  dsimp only
  refine lt_min (by norm_num) ?_
  rw [Finset.lt_fold_min]
  refine ⟨by norm_num, ?_⟩
  intro t ht
  obtain ⟨π', _, rfl⟩ := Finset.mem_image.mp ht
  exact lt_min (X.inner_formal word sign n' π').choose_spec.choose_spec.2.1
    (div_pos (by norm_num) (mul_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))))

/-- A flag shift from band `j` is at most `exp (|ν|₁ s)` where the real parts from `j` on are at most `s`. -/
theorem norm_flagShiftFrom_le_of_abs (E : FlagChartExtension D) (j : ℕ) (ν : Space m)
    (x : ComplexSpace (n + k)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s) :
    ‖flagShiftFrom E j ν x‖ ≤ Real.exp ((∑ l : Fin m, |ν l|) * s) := by
  rw [norm_flagShiftFrom]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro l _
  split_ifs with h
  · have hab : |ν l * (flagScales E x l).re| ≤ |ν l| * s := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hs l h) (abs_nonneg _)
    linarith [neg_abs_le (ν l * (flagScales E x l).re)]
  · rw [neg_zero]; exact mul_nonneg (abs_nonneg _) hs0

/-- The scalar bound of one tail term of a retired optimal order at its own fringe. -/
theorem later_tail_scalar {o sh pe Ko a card Ct L em Kf ρ r cl C₀ bud : ℝ} {N Q : ℕ}
    (ho : o ≤ Ko) (ho0 : 0 ≤ o) (hsh0 : 0 ≤ sh) (hsh : sh ≤ Real.exp (a * (r + 1)))
    (hpe0 : 0 ≤ pe)
    (hpe : pe ≤ card * (Ct * Real.exp (-((N : ℝ) * L))) *
      ((((Q : ℝ) + 1) * (Kf * Real.exp (em * (r + 1)) / (ρ / 2) + 1)) ^ Q))
    (hcard : 0 ≤ card) (hCt : 0 ≤ Ct) (hKf : 0 ≤ Kf) (hρ : 0 < ρ) (hem : 0 ≤ em) (hr : 0 ≤ r)
    (hL : 3 / 4 * cl * r - C₀ ≤ L)
    (hN : max 0 bud + 1 + a + (Q : ℝ) * em ≤ 3 / 4 * (N : ℝ) * cl) :
    o * (sh * pe) ≤ (Ko * Real.exp a * (card * Ct * Real.exp ((N : ℝ) * |C₀|) *
        ((((Q : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ Q) * Real.exp ((Q : ℝ) * em))) *
      Real.exp (-((bud + 1 / 2) * r)) := by
  set Xe := Real.exp (em * (r + 1)) with hXe
  have hX1 : 1 ≤ Xe := Real.one_le_exp (by positivity)
  have hbase : Kf * Xe / (ρ / 2) + 1 ≤ (2 * Kf / ρ + 1) * Xe := by
    have h1 : Kf * Xe / (ρ / 2) = 2 * Kf / ρ * Xe := by field_simp
    rw [h1]; nlinarith
  have hb0 : 0 ≤ ((Q : ℝ) + 1) * (Kf * Xe / (ρ / 2) + 1) := by positivity
  have hpow : (((Q : ℝ) + 1) * (Kf * Xe / (ρ / 2) + 1)) ^ Q ≤
      (((Q : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ Q * Real.exp ((Q : ℝ) * em * (r + 1)) := by
    have h1 := pow_le_pow_left₀ hb0 (mul_le_mul_of_nonneg_left hbase (by positivity : (0 : ℝ) ≤ (Q : ℝ) + 1)) Q
    refine h1.trans (le_of_eq ?_)
    rw [← mul_assoc, mul_pow, mul_assoc (Q : ℝ), Real.exp_nat_mul, hXe]
  have hexpL : Real.exp (-((N : ℝ) * L)) ≤
      Real.exp ((N : ℝ) * |C₀|) * Real.exp (-(3 / 4 * (N : ℝ) * cl * r)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 := mul_le_mul_of_nonneg_left hL hN0
    have h2 : C₀ ≤ |C₀| := le_abs_self C₀
    nlinarith
  have hfin : Real.exp (a * (r + 1)) * Real.exp (-(3 / 4 * (N : ℝ) * cl * r)) *
      Real.exp ((Q : ℝ) * em * (r + 1)) ≤
      Real.exp a * Real.exp ((Q : ℝ) * em) * Real.exp (-((bud + 1 / 2) * r)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right hN hr
    have h2 : bud + 1 / 2 ≤ max 0 bud + 1 := by have := le_max_right 0 bud; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hr
    nlinarith
  have hpe' : pe ≤ card * Ct * Real.exp ((N : ℝ) * |C₀|) * (((Q : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ Q *
      (Real.exp (-(3 / 4 * (N : ℝ) * cl * r)) * Real.exp ((Q : ℝ) * em * (r + 1))) := by
    refine hpe.trans ?_
    have hc1 : 0 ≤ card * Ct := mul_nonneg hcard hCt
    calc card * (Ct * Real.exp (-((N : ℝ) * L))) * ((((Q : ℝ) + 1) * (Kf * Xe / (ρ / 2) + 1)) ^ Q)
        ≤ card * (Ct * (Real.exp ((N : ℝ) * |C₀|) * Real.exp (-(3 / 4 * (N : ℝ) * cl * r)))) *
          ((((Q : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ Q * Real.exp ((Q : ℝ) * em * (r + 1))) := by
          gcongr
      _ = _ := by ring
  have hsp : sh * pe ≤ Real.exp (a * (r + 1)) * (card * Ct * Real.exp ((N : ℝ) * |C₀|) *
      (((Q : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ Q *
      (Real.exp (-(3 / 4 * (N : ℝ) * cl * r)) * Real.exp ((Q : ℝ) * em * (r + 1)))) :=
    mul_le_mul hsh hpe' hpe0 (Real.exp_pos _).le
  have hKo0 : 0 ≤ Ko := ho0.trans ho
  have hall := mul_le_mul ho hsp (mul_nonneg hsh0 hpe0) hKo0
  refine hall.trans ?_
  have hA : 0 ≤ card * Ct * Real.exp ((N : ℝ) * |C₀|) * (((Q : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ Q := by
    positivity
  have := mul_le_mul_of_nonneg_left hfin (mul_nonneg hKo0 hA)
  calc Ko * (Real.exp (a * (r + 1)) * (card * Ct * Real.exp ((N : ℝ) * |C₀|) *
        (((Q : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ Q *
        (Real.exp (-(3 / 4 * (N : ℝ) * cl * r)) * Real.exp ((Q : ℝ) * em * (r + 1)))))
      = Ko * (card * Ct * Real.exp ((N : ℝ) * |C₀|) * (((Q : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ Q) *
        (Real.exp (a * (r + 1)) * Real.exp (-(3 / 4 * (N : ℝ) * cl * r)) *
          Real.exp ((Q : ℝ) * em * (r + 1))) := by ring
    _ ≤ Ko * (card * Ct * Real.exp ((N : ℝ) * |C₀|) * (((Q : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ Q) *
        (Real.exp a * Real.exp ((Q : ℝ) * em) * Real.exp (-((bud + 1 / 2) * r))) := this
    _ = _ := by ring

set_option maxHeartbeats 16000000 in
/-- `later_jets_P4P5_proof` for any function with the family identity of the transition at `σ(l)`, at every band
with `j + 1 ≤ m`. -/
theorem later_jets_P4P5_gen (hmodel : IsAdditiveModel model)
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
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hlast : t.band.val + 1 ≤ m) (hl : (primaryLead (G.primary r0)).val < t.band.val) (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val) (hj : t.band.val = flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (f : ComplexSpace (n + k) → ℂ)
    (hfam : ∀ (Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ)
    (hNpar : ∀ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
      matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn e)
    (hNch : ∀ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues), ∀ c ∈ ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms,
      matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn e ∧
        matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
          (flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1) ≤ Nn e)
    (x : ComplexSpace (n + k))
    (hroom₀ : (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G)
    (hroom₁ : (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G),
      f x =
      ∑ᶠ p : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p) : ℂ) *
        ((((∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                  (additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
                  (fun _ => 0) t.band.val t.band.isLt.le
                  (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) -
        (∑ c ∈ ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
                  (fun _ => 0) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)))) +
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                (fun y => additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues)
                    e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) p y -
                  additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) y)
                (fun _ => 0) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          f
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set n' := additiveCharge hmodel G t.prefixValues with hn'
  set tr := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht
    with htr
  set P := additiveGeomPresentation hmodel X G with hPdef
  have hP0 : 0 < P.count := by show 0 < 5 + 6 * m; omega
  set S := largeTermIndex X word t.sign n' with hSdef
  set s := flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) with hsdef
  set sl := flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) with hsldef
  set em := additivePrefixExponentMass hmodel X G with hemdef
  have hem0 : 0 ≤ em := additivePrefixExponentMass_nonneg hmodel X G
  obtain ⟨hcl, C₀, hlow⟩ := innerLeadLog_re_lower hmodel X G word R' hc t.band hj
  set cl := F.coefficient (primaryLead (G.primary r0)) t.band with hcldef
  -- the orders
  let νf : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) →
      Space m := fun e => largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2
  let Qd : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => P.matchDegree t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))
  let N₀ : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => ⌈4 / 3 * (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cl⌉₊
  let Nb : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => max (matchesBoundAux P t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) (s + 1))
      (tr.terms.sup fun c => max
        (matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (s + 1))
        (matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (sl + 1)))
  let Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => max (N₀ e) (Nb e)
  have hNpar : ∀ e ∈ S, matchesBoundAux P t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) (s + 1) ≤ Nn e :=
    fun e _ => (le_max_left _ _).trans (le_max_right _ _)
  have hNch : ∀ e ∈ S, ∀ c ∈ tr.terms,
      matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (s + 1) ≤ Nn e ∧
        matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (sl + 1) ≤ Nn e := by
    intro e _ c hc'
    have h := Finset.le_sup (f := fun c => max
        (matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (s + 1))
        (matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (sl + 1))) hc'
    have h2 : Nb e ≤ Nn e := le_max_right _ _
    have h3 : (tr.terms.sup fun c => max
        (matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (s + 1))
        (matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (sl + 1))) ≤ Nb e := le_max_right _ _
    exact ⟨(le_max_left _ _).trans (h.trans (h3.trans h2)), (le_max_right _ _).trans (h.trans (h3.trans h2))⟩
  -- the tail kernels
  let tailK : ℤ → (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) →
      (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ := fun p e y =>
    additivePrefix_innerFormalKernel hmodel X G word t.sign n' e.1 r0 (logChoiceUnitCount e.2.1)
        (logChoiceUnitCount e.2.2) (Nn e) p y -
      additiveFormalInner hmodel X G r0 word t.sign n' e.1 (logChoiceUnitCount e.2.1)
        (logChoiceUnitCount e.2.2) (Nn e) y
  have htailan : ∀ p e, AnalyticOnNhd ℂ (tailK p e)
      {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} :=
    fun p e y hy =>
      (analyticOnNhd_additivePrefix_innerFormalKernel_wideRoom hmodel X G word t.sign n' e.1 r0 _ _ _ p y hy).sub
        (analyticOnNhd_additiveFormalInner_wideRoom hmodel X G r0 word t.sign n' e.1 _ _ _ y hy)
  let rem : ℤ → ComplexSpace (n + k) → ℂ := fun p x =>
    ∑ e ∈ S, largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
      (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) x *
        paramExtract P (tailK p e) (fun _ => 0) t.band.val t.band.isLt.le
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) x)
  obtain ⟨Ll, hLl0, hLl⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (primaryLead (G.primary r0))
    (by omega)
  refine later_jets_of_binned_family_rem_fun hmodel X G word R' T hrooms t ht hlast f S νf
    (fun e => largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun _ e => additiveFormalInner hmodel X G r0 word t.sign n' e.1
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
    (innerLeadLog G r0) ?han ⟨Ll, hLl0, fun x₀ x h₀ h₁ => ?hlip⟩
    (fun e he => Set.mem_union_right _
      ⟨r0, t.sign, n', e.1, e.2.1, e.2.2, hc, (Finset.mem_sigma.mp he).1, rfl⟩)
    (fun e => analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun _ e => analyticOnNhd_additiveFormalInner_wideRoom hmodel X G r0 word t.sign n' e.1 _ _ _)
    ?hkbd
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (largeTerm_count_le hmodel X G word hc t e he))
    rem ?hremAn ?hremBd
    (fun x _ h0 h1 => hfam Nn hNpar hNch x h0 h1)
  case han =>
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  case hlip =>
    have h := hLl x₀ x h₀ h₁
    have heq : innerLeadLog G r0 x - innerLeadLog G r0 x₀ =
        nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x -
          nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x₀ := by
      simp only [innerLeadLog]; ring
    rw [heq]; exact h
  case hkbd =>
    intro Y e _
    obtain ⟨M, c, hM, hc0, hb⟩ := exists_additiveFormalInner_bound hmodel X G r0 word t.sign n' e.1
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e)
    refine ⟨M * (1 + max Y 0) ^ c, by positivity, fun y p y' _ _ hmid _ hY _ => ?_⟩
    refine (hb (y'.1, (0, y'.2)) hmid).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hc0) hM
    have := le_max_left Y 0
    linarith
  case hremAn =>
    intro p x hx32 h0 _
    have hρo := additiveOrdRadius_pos X G
    have hgeom : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith) hx32
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hgeom).1.1.1.1.1
    refine Finset.analyticAt_fun_sum _ fun e _ => ?_
    refine (analyticAt_comp_of (analyticAt_complexOrdinaryPart_local x)
      (analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 _ hgeom)).mul
      ((analyticAt_flagShiftFrom_local _ _ _ hE).mul ?_)
    exact analyticAt_paramExtract P (htailan p e) _ _ _ hgeom analyticAt_const h0
  case hremBd =>
    set Nmax : ℕ := S.sup Nn with hNmax
    have hprop := propInner_pos X word t.sign n'
    set pr := propInner X word t.sign n' with hpr
    refine ⟨(C₀ + 1 / 4 + Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr)) / (3 / 4 * cl),
      fun ρ Kf hρ hρ1 hKf1 => ?_⟩
    have hob : ∀ e : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))),
        ∃ Ko : ℝ, 0 ≤ Ko ∧ ∀ w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G),
          ‖largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 w‖ ≤ Ko := by
      intro e
      have hρo := additiveOrdRadius_pos X G
      have hsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
          additiveGeomOrdDomain X G :=
        Metric.closedBall_subset_ball (by linarith)
      obtain ⟨C, hC⟩ := (isCompact_closedBall (complexify b)
        (3 / 2 * additiveOrdRadius X G)).exists_bound_of_continuousOn
        ((analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2).continuousOn.mono hsub)
      exact ⟨max C 0, le_max_right _ _,
        fun w hw => (hC w (Metric.ball_subset_closedBall hw)).trans (le_max_left _ _)⟩
    choose Ko hKo0 hKo using hob
    have htb : ∀ e : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))),
        ∃ Ct : ℝ, 0 ≤ Ct ∧ (e ∈ S → ∀ (y : ComplexSpace (n + k)) (p : ℤ)
          (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n),
          |16 * (innerLeadLog G r0 y).re - p| ≤ 4 → y' ∈ additiveGeomMidRoom hmodel X G → ‖y'.1‖ ≤ Kf + 2 →
          y'.1 (slotHq m) = P.argument (slotHq m) y → Nn e ≤ binOrderInner X word t.sign n' p →
          ‖tailK p e (y'.1, (0, y'.2))‖ ≤ Ct * Real.exp (-((Nn e : ℝ) * (innerLeadLog G r0 y).re))) := by
      intro e
      by_cases he : e ∈ S
      · obtain ⟨Ct, hCt0, h⟩ := additivePrefix_innerFormalTail_bound hmodel X G hc word t.sign n' e.1
          (Finset.mem_sigma.mp he).1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Kf + 2) (Nn e)
        exact ⟨Ct, hCt0, fun _ => h⟩
      · exact ⟨0, le_rfl, fun h => absurd h he⟩
    choose Ct hCt0 hCt using htb
    let card : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℝ :=
      fun e => ((matchingFinset P t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))).card : ℝ)
    refine ⟨∑ e ∈ S, Ko e * Real.exp (∑ l : Fin m, |νf e l|) * (card e * Ct e * Real.exp ((Nn e : ℝ) * |C₀|) *
        ((((Qd e : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ (Qd e)) * Real.exp ((Qd e : ℝ) * em)),
      Finset.sum_nonneg fun e _ => by have := hKo0 e; have := hCt0 e; positivity, ?_⟩
    intro r sw p y hsw0 hswmin hMr hr0 hy32 hpoly hcur hlat hRj hRjup hfac hpwin
    -- the side weight is at least 16
    have hsw16 : 16 ≤ sw := by
      let Pinit := buildInitialPlan_local
        ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G)) R'
      have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
        le_max_right _ _
      exact (additivePrefixSideWeight_bounds hmodel X G word Pinit.working hwplan).1.trans hswmin
    -- the real parts from band `j` on
    have hscl : ∀ l : Fin m, t.band.val ≤ l.val →
        |(flagScales (additiveChartExtension G) y l).re| ≤ r + 1 := by
      intro l hl
      rcases eq_or_lt_of_le hl with h | h
      · have hl' : l = t.band := Fin.ext h.symm
        subst hl'
        rw [abs_le]; constructor <;> linarith
      · have h1 := hlat l (Fin.lt_def.mpr h)
        have h2 : r / sw ≤ r := div_le_self hr0 (by linarith)
        linarith
    -- the inner logarithm at its fringe
    have hL := hlow r sw y hsw0 hswmin hr0 hy32 hlat hRj
    -- the bins are beyond the orders
    have hbin : ∀ e ∈ S, Nn e ≤ binOrderInner X word t.sign n' p := by
      intro e he
      have hNe : (Nn e : ℝ) ≤ Nmax := by exact_mod_cast Finset.le_sup (f := Nn) he
      unfold binOrderInner
      apply Nat.le_floor
      have hp1 : (innerLeadLog G r0 y).re - 1 / 4 ≤ (p : ℝ) / 16 := by
        rw [abs_le] at hpwin; linarith [hpwin.1]
      have hcl0 : 0 < 3 / 4 * cl := by positivity
      have hMr' : C₀ + 1 / 4 + Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr) ≤ 3 / 4 * cl * r := by
        have := (div_le_iff₀ hcl0).mp hMr
        linarith
      have hlog : Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr) ≤ (p : ℝ) / 16 := by linarith
      have hexp : 4 / 3 * ((Nmax : ℝ) + 1) / pr ≤ binAnchor p := by
        unfold binAnchor
        have hpos : 0 < 4 / 3 * ((Nmax : ℝ) + 1) / pr := by positivity
        calc 4 / 3 * ((Nmax : ℝ) + 1) / pr = Real.exp (Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr)) :=
              (Real.exp_log hpos).symm
          _ ≤ Real.exp ((p : ℝ) / 16) := Real.exp_le_exp.mpr hlog
      have h1 : (Nmax : ℝ) + 1 ≤ 3 / 4 * pr * binAnchor p := by
        have := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 3 / 4 * pr)
        have h2 : 3 / 4 * pr * (4 / 3 * ((Nmax : ℝ) + 1) / pr) = (Nmax : ℝ) + 1 := by field_simp
        linarith
      linarith
    -- the shifted arguments at band `j`
    have hsh2 : ∀ u, ‖P.shifted t.band.val u y‖ ≤ Kf * Real.exp (em * (r + 1)) := by
      intro u
      simp only [FlagPresentation.shifted, norm_mul]
      have h1 := norm_flagShiftFrom_le_of_abs (additiveChartExtension G) t.band.val (P.exponent u) y
        (by linarith) hscl
      have h3 : (∑ l : Fin m, |P.exponent u l|) ≤ em := by
        rw [hemdef, additivePrefixExponentMass]
        have hs' : (∑ l : Fin m, |additiveGeomExponent hmodel X G u l|) ≤
            ∑ t' : Fin (5 + 6 * m), ∑ l : Fin m, |additiveGeomExponent hmodel X G t' l| :=
          Finset.single_le_sum (f := fun t' => ∑ l : Fin m, |additiveGeomExponent hmodel X G t' l|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
        have hc' : 0 ≤ ∑ u : Fin m, |chargeBaseShift hmodel G u| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        change (∑ l : Fin m, |additiveGeomExponent hmodel X G u l|) ≤ _
        linarith
      have h4 : Real.exp ((∑ l : Fin m, |P.exponent u l|) * (r + 1)) ≤ Real.exp (em * (r + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h3 (by linarith))
      rw [mul_comm Kf]
      exact mul_le_mul (h1.trans h4) (hfac u) (norm_nonneg _) (Real.exp_pos _).le
    -- per term
    show ‖∑ e ∈ S, largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y) *
      (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y *
        paramExtract P (tailK p e) (fun _ => 0) t.band.val t.band.isLt.le
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    rw [norm_mul, norm_mul]
    have hsh := norm_flagShiftFrom_le_of_abs (additiveChartExtension G) t.band.val (νf e) y
      (by linarith) hscl
    have hf : ∀ v : Fin P.count → ℂ, (∀ u, ¬ P.Early t.band.val u → v u = 0) → ‖v‖ ≤ ρ / 2 →
        AnalyticAt ℂ (tailK p e) ((P.pointAt t.band.val y).1 + v, ((0 : ℂ), complexOrdinaryPart y)) ∧
          ‖tailK p e ((P.pointAt t.band.val y).1 + v, ((0 : ℂ), complexOrdinaryPart y))‖ ≤
            Ct e * Real.exp (-((Nn e : ℝ) * (innerLeadLog G r0 y).re)) := by
      intro v hv hvn
      have hall : ∀ u, ‖((P.pointAt t.band.val y).1 + v) u - (P.pointAt (t.band.val + 1) y).1 u‖ ≤ ρ := by
        intro u
        have h1 : ((P.pointAt t.band.val y).1 + v) u - (P.pointAt (t.band.val + 1) y).1 u =
            v u + ((P.pointAt t.band.val y).1 u - (P.pointAt (t.band.val + 1) y).1 u) := by
          simp only [Pi.add_apply]; ring
        rw [h1, presentation_pointAt_succ_sub P t.band.val y u]
        have hvu : ‖v u‖ ≤ ρ / 2 := (norm_le_pi_norm v u).trans hvn
        split_ifs with hu
        · exact (norm_add_le _ _).trans (by linarith [hcur u hu])
        · rw [add_zero]; linarith
      obtain ⟨hmid, hnorm⟩ := hpoly ((P.pointAt t.band.val y).1 + v, complexOrdinaryPart y) rfl hall
      have hnot : ¬ P.Early t.band.val (slotHq m) := by
        show ¬ flagFirstIndex (P.exponent (slotHq m)) < t.band.val
        rw [flagFirstIndex_slotHq hmodel X G hc]; omega
      have hslot : ((P.pointAt t.band.val y).1 + v) (slotHq m) = P.argument (slotHq m) y := by
        simp only [Pi.add_apply, hv _ hnot, add_zero, FlagPresentation.pointAt, if_neg hnot]
      refine ⟨htailan p e ((P.pointAt t.band.val y).1 + v, ((0 : ℂ), complexOrdinaryPart y))
        (additiveGeomMidRoom_subset_wideRoom hmodel X G hmid), ?_⟩
      exact hCt e he y p ((P.pointAt t.band.val y).1 + v, complexOrdinaryPart y) hpwin hmid hnorm hslot
        (hbin e he)
    have hpe := norm_paramExtract_le_of_polydisc P hP0 (tailK p e) t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y
      (ρ := ρ / 2) (B := Ct e * Real.exp (-((Nn e : ℝ) * (innerLeadLog G r0 y).re)))
      (W := Kf * Real.exp (em * (r + 1))) (by positivity) (by have := hCt0 e; positivity) (by positivity)
      hf hsh2
    have hNe' : max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em ≤
        3 / 4 * (Nn e : ℝ) * cl := by
      have h1 : (N₀ e : ℝ) ≤ Nn e := by exact_mod_cast le_max_left _ _
      have h2 : 4 / 3 * (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cl ≤ N₀ e :=
        Nat.le_ceil _
      have h3 := h2.trans h1
      rw [div_le_iff₀ hcl] at h3
      linarith
    exact later_tail_scalar (hKo e _ hy32) (norm_nonneg _) (norm_nonneg _) hsh (norm_nonneg _) hpe
      (by positivity) (hCt0 e) (by linarith) hρ hem0 hr0 hL hNe'

set_option maxHeartbeats 16000000 in
theorem later_jets_P4P5_proof (hmodel : IsAdditiveModel model)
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
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hlast : t.band.val + 1 < m) (hl : (primaryLead (G.primary r0)).val < t.band.val) (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val) (hj : t.band.val = flagFirstIndex (F.coefficient (primaryLead (G.primary r0)))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  exact later_jets_P4P5_gen hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlast.le hl hs hj _
    (fun Nn hNpar hNch x h0 h1 => additiveTransitionFun_P4P5_family hmodel X G word hc t hband hpres hl hs hj hlast
      _ (fun c hc' => ((((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).exact_terms c).mp hc').1) Nn hNpar hNch x h0 h1)

end Hilbert16.AdditiveA
