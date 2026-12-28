import Mathlib.Topology.MetricSpace.Thickening
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.ChartGapLine
import Hilbert16.BoxKernels.EndpointGerm
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.PowerChartGap
import Hilbert16.BoxKernels.PowerLetter
import Hilbert16.BoxKernels.PowerLetterGraph
import Hilbert16.BoxKernels.PowerOrdinary
import Hilbert16.BoxKernels.PowerTiedIdentity
import Hilbert16.BoxKernels.PowerTransferGap
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConstantStateEndpoints
/-!
# Finite equal-end cover of short clock-power passages

An equal-end ordinary kernel is determined by the profile coefficients, the
amplitude, one logarithm, and the initial chart state. On a compact family of
such arguments the analytic balls admit a finite subcover, and some positive
thickening of the family lies in that subcover. A subarc at the same parameter
point whose packed clock-power argument lies in the thickening, and whose
endpoints meet an open chart room, is a terminal subarc of the corresponding
letter.
Source: 10-terminal.tex:180–195,764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

variable {r : ℕ}

/-- A clock-power argument is the coefficient block, the amplitude, the two
endpoint logarithms, and the initial chart state. -/
theorem powerArgument_eq_passage (q : Space (r + 4)) :
    q = Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (passageCoeff (Fin.init q)) (passageSlope (Fin.init q)))
      (passageStart (Fin.init q))) (passageFinish (Fin.init q)))
      (q (Fin.last (r + 3))) := by
  let p3 : Space (r + 3) := Fin.init q
  let p2 : Space (r + 2) := Fin.init p3
  let p1 : Space (r + 1) := Fin.init p2
  let p0 : Space r := Fin.init p1
  have hq : q = Fin.snoc p3 (q (Fin.last (r + 3))) :=
    (Fin.snoc_init_self (q := q)).symm
  have h3 : p3 = Fin.snoc p2 (passageFinish p3) := by
    have hlast : passageFinish p3 = p3 (Fin.last (r + 2)) := by
      unfold passageFinish
      rfl
    rw [hlast]
    exact (Fin.snoc_init_self (q := p3)).symm
  have hstart : passageStart p3 = p2 (Fin.last (r + 1)) := by
    unfold passageStart p2 Fin.init
    rfl
  have h2 : p2 = Fin.snoc p1 (passageStart p3) := by
    rw [hstart]
    exact (Fin.snoc_init_self (q := p2)).symm
  have hslope : passageSlope p3 = p1 (Fin.last r) := by
    unfold passageSlope p1 p2 Fin.init
    rfl
  have h1 : p1 = Fin.snoc p0 (passageSlope p3) := by
    rw [hslope]
    exact (Fin.snoc_init_self (q := p1)).symm
  have hcoeff : p0 = passageCoeff p3 := by
    funext j
    unfold p0 p1 p2 p3 passageCoeff Fin.init
    rfl
  refine Eq.trans hq ?_
  refine congrArg (fun t : Space (r + 3) =>
    Fin.snoc (α := fun _ => ℝ) t (q (Fin.last (r + 3)))) ?_
  refine Eq.trans h3 ?_
  refine congrArg (fun t : Space (r + 2) =>
    Fin.snoc (α := fun _ => ℝ) t (passageFinish p3)) ?_
  refine Eq.trans h2 ?_
  refine congrArg (fun t : Space (r + 1) =>
    Fin.snoc (α := fun _ => ℝ) t (passageStart p3)) ?_
  refine Eq.trans h1 ?_
  refine congrArg (fun t : Space r =>
    Fin.snoc (α := fun _ => ℝ) t (passageSlope p3)) ?_
  exact hcoeff

/-- Ordinary equal-end data packaged with the clock-power passage field. -/
structure PowerEqualEndKernelChart (lam : ℝ) (exponent : Fin r → ℝ)
    (g : Space r × ℝ → ℝ) (q : Space (r + 4)) where
  radius : ℝ
  radius_pos : 0 < radius
  kernel : ScalarKernel (r + 4)
  extension : OrdinaryKernelExtension kernel
  domain_eq : kernel.domain = ball q radius
  input_eq : kernel.input = fun x => x (Fin.last (r + 3))
  field_eq : kernel.field =
    fun x =>
      passageSlope (Fin.init x.1) *
        (passageFinish (Fin.init x.1) - passageStart (Fin.init x.1)) *
        Real.rpow (Real.exp (logSegment
          (passageStart (Fin.init x.1))
          (passageFinish (Fin.init x.1))
          x.2.1)) lam *
        g (logSegmentProfile exponent
          (passageCoeff (Fin.init x.1))
          (passageStart (Fin.init x.1))
          (passageFinish (Fin.init x.1))
          x.2.1,
          x.2.2)

theorem exists_power_equal_end_kernel_chart
    (lam : ℝ) (exponent : Fin r → ℝ) (g : Space r × ℝ → ℝ)
    (Dg : Set (Space r × ℝ)) (hDg : IsOpen Dg) (hg : AnalyticOnNhd ℝ g Dg)
    (q : Space (r + 4))
    (hequal : passageFinish (Fin.init q) = passageStart (Fin.init q))
    (hanchor : (fun j => passageCoeff (Fin.init q) j *
        Real.exp (exponent j * passageStart (Fin.init q)),
      q (Fin.last (r + 3))) ∈ Dg) :
    Nonempty (PowerEqualEndKernelChart lam exponent g q) := by
  let c0 : Space r := passageCoeff (Fin.init q)
  let b0 : ℝ := passageSlope (Fin.init q)
  let u0 : ℝ := passageStart (Fin.init q)
  let z0 : ℝ := q (Fin.last (r + 3))
  have hdec := powerArgument_eq_passage q
  rw [hequal] at hdec
  obtain ⟨center, ρ, hρ, Ker, E, hcenter, hdom, _hclosed, _hkind, _hrole, hinput, hfield⟩ :=
    exists_power_equal_end_ordinary_kernel lam exponent g Dg hDg hg c0 b0 u0 z0 hanchor
  have hcq : center = q := by
    rw [hcenter]
    simpa [c0, b0, u0, z0] using hdec.symm
  exact ⟨{
    radius := ρ
    radius_pos := hρ
    kernel := Ker
    extension := E
    domain_eq := by rw [hdom, hcq]
    input_eq := hinput
    field_eq := hfield
  }⟩

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Finitely many equal-end letters cover a thickening of a compact equal-end
family. Every subarc at that parameter point whose packed argument lies in the
thickening, and whose endpoints meet an open chart room, is a terminal subarc
of one of those letters. -/
theorem exists_finite_power_equal_end_letter
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    (equalEndSet : Set (Space (N.profiles.count + 4)))
    (hK : IsCompact equalEndSet)
    (Dg : Set (Space N.profiles.count × ℝ)) (hDg : IsOpen Dg)
    (hg : AnalyticOnNhd ℝ (fun Y => N.factor.value p Y.1 Y.2) Dg)
    (hequal : ∀ q ∈ equalEndSet,
      passageFinish (Fin.init q) = passageStart (Fin.init q))
    (hanchor : ∀ q ∈ equalEndSet,
      ((fun j => passageCoeff (Fin.init q) j *
          Real.exp ((N.profiles.clockPower j : ℝ) * passageStart (Fin.init q)),
        q (Fin.last (N.profiles.count + 3))) ∈ Dg)) :
    let exponent : Fin N.profiles.count → ℝ := fun j => (N.profiles.clockPower j : ℝ)
    let lam : ℝ := (N.clockPower : ℝ)
    let g : Space N.profiles.count × ℝ → ℝ := fun Y => N.factor.value p Y.1 Y.2
    let coefficient : PolynomialVectorField → Space N.profiles.count :=
      fun _ j => N.profiles.coefficient j p
    let amplitude : PolynomialVectorField → ℝ := fun _ => N.amplitude p
    ∃ (δ : ℝ) (_hδ : 0 < δ)
      (chart : ∀ q : equalEndSet, PowerEqualEndKernelChart lam exponent g q.1)
      (t : Finset equalEndSet) (L : equalEndSet → TerminalLetter),
      (∀ q, L q = powerEqualEndLetter (chart q).kernel q.1 (chart q).radius
        (chart q).radius_pos (chart q).domain_eq (chart q).extension
        coefficient amplitude) ∧
      thickening δ equalEndSet ⊆ ⋃ c ∈ t, ball c.1 ((chart c).radius / 2) ∧
      ∀ {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
        (subarc : ScalarSubarc P V curve start finish)
        (hparam : A.parameter V = p)
        (harg : endpointPowerArgument N p (endpointPair (curve start) (curve finish)) ∈
          thickening δ equalEndSet)
        (chartRoom : Set (Space 4)) (hchartOpen : IsOpen chartRoom)
        (heChart : endpointPair (curve start) (curve finish) ∈ chartRoom)
        (hclockL : ∀ y ∈ chartRoom, y 0 = endpointChartClock (P := P) p leftEndpoint y)
        (hstateL : ∀ y ∈ chartRoom, y 1 = endpointChartState (P := P) p leftEndpoint y)
        (hclockR : ∀ y ∈ chartRoom, y 2 = endpointChartClock (P := P) p rightEndpoint y)
        (hstateR : ∀ y ∈ chartRoom, y 3 = endpointChartState (P := P) p rightEndpoint y),
        ∃ c ∈ t, Nonempty (TerminalSubarc (L c) V curve start finish) := by
  intro exponent lam g coefficient amplitude
  have hg' : AnalyticOnNhd ℝ g Dg := by
    simpa [g] using hg
  have hchart : ∀ q : equalEndSet, Nonempty (PowerEqualEndKernelChart lam exponent g q.1) := by
    intro q
    exact exists_power_equal_end_kernel_chart lam exponent g Dg hDg hg' q.1
      (hequal q.1 q.2) (by simpa [exponent] using hanchor q.1 q.2)
  let chart : ∀ q : equalEndSet, PowerEqualEndKernelChart lam exponent g q.1 :=
    fun q => Classical.choice (hchart q)
  let U : equalEndSet → Set (Space (N.profiles.count + 4)) :=
    fun q => ball q.1 ((chart q).radius / 2)
  have hUcover : equalEndSet ⊆ ⋃ q, U q := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    exact mem_ball_self (half_pos (chart ⟨x, hx⟩).radius_pos)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) hUcover
  have hopen : IsOpen (⋃ c ∈ t, U c) :=
    isOpen_biUnion fun _ _ => isOpen_ball
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hopen ht
  let L : equalEndSet → TerminalLetter := fun q =>
    powerEqualEndLetter (chart q).kernel q.1 (chart q).radius (chart q).radius_pos
      (chart q).domain_eq (chart q).extension coefficient amplitude
  refine ⟨δ, hδ, chart, t, L, fun q => rfl, by simpa [U] using hthick, ?_⟩
  intro V curve start finish subarc hparam harg chartRoom hchartOpen heChart
    hclockL hstateL hclockR hstateR
  let e : Space 4 := endpointPair (curve start) (curve finish)
  have heC : e ∈ chartRoom := by simpa [e] using heChart
  have hleft : Fin.append p (planeCoordinates (leftEndpoint e)) ∈ P.region := by
    simpa [e, hparam, leftEndpoint, endpointPair] using
      subarc.admissible start ⟨le_rfl, subarc.ordered.le⟩
  have hright : Fin.append p (planeCoordinates (rightEndpoint e)) ∈ P.region := by
    simpa [e, hparam, rightEndpoint, endpointPair] using
      subarc.admissible finish ⟨subarc.ordered.le, le_rfl⟩
  have hfinish : Fin.append p (planeCoordinates (curve finish)) ∈ P.region := by
    simpa [hparam] using subarc.admissible finish ⟨subarc.ordered.le, le_rfl⟩
  have hargE : endpointPowerArgument N p e ∈ thickening δ equalEndSet := by
    simpa [e] using harg
  have hcovered : endpointPowerArgument N p e ∈ ⋃ c ∈ t, U c := hthick hargE
  have hmem : ∃ c ∈ t, endpointPowerArgument N p e ∈ U c := by
    simpa [mem_iUnion] using hcovered
  obtain ⟨c, hct, hballArg⟩ := hmem
  have hpos0 : 0 < e 0 := by
    rw [hclockL e heC, endpointChartClock]
    exact P.positive_clock _ hleft
  have hpos2 : 0 < e 2 := by
    rw [hclockR e heC, endpointChartClock]
    exact P.positive_clock _ hright
  have hpackE := powerKernelArgument_eq_endpointPower N p e (coefficient V) (amplitude V)
    (fun _ => rfl) rfl (hclockL e heC) (hstateL e heC) (hclockR e heC)
  have heBase : Fin.append (Fin.snoc (coefficient V) (amplitude V)) e ∈
      powerLetterBase (r := N.profiles.count) c.1 ((chart c).radius / 2) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [powerLetterEndpoint_append]
      exact hpos0
    · rw [powerLetterEndpoint_append]
      exact hpos2
    · rw [hpackE]
      simpa [U] using hballArg
  have hrecovery : A.field p = V := by
    rw [← hparam]
    exact A.recovery V subarc.degree
  have hnonsingular : V.toFun (curve finish) ≠ 0 := by
    rw [← hrecovery]
    exact Hilbert16.TerminalModels.scalar_piece_nonsingular P p (curve finish) hfinish
  have hclock : ∃ horizontal : Bool,
      physicalClock horizontal (V.toFun (curve finish)) ≠ 0 := by
    by_cases hx : (V.toFun (curve finish)).1 = 0
    · refine ⟨false, ?_⟩
      change (V.toFun (curve finish)).2 ≠ 0
      intro hy
      exact hnonsingular (Prod.ext hx hy)
    · exact ⟨true, hx⟩
  obtain ⟨horizontal, htrans⟩ := hclock
  have hadmissible : ∀ s ∈ Icc start finish,
      curve s ∈ {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
    intro s hs
    simpa [hparam] using subarc.admissible s hs
  obtain ⟨G, ⟨hduration, hfollows⟩, hstay, _hhorizontal, hleftFlow⟩ :=
    Hilbert16.BoxKernels.exists_endpoint_flow_germ_in_region V curve subarc.solution
      start finish subarc.ordered
      {z | Fin.append p (planeCoordinates z) ∈ P.region} (P.region_fiber_open p)
      hadmissible horizontal htrans
  have htime : G.time e = finish - start := by simpa [e] using hduration
  have hhit : G.flow e (G.time e) = rightEndpoint e := by
    rw [htime]
    have h := hfollows (finish - start) ⟨(sub_pos.mpr subarc.ordered).le, le_rfl⟩
    simpa [e, rightEndpoint, endpointPair] using h
  have hzero : G.mismatch e = 0 := by
    simp [EndpointFlowGerm.mismatch, hhit]
  have hdomE : endpointPowerArgument N p e ∈ (chart c).kernel.domain := by
    rw [(chart c).domain_eq]
    exact ball_subset_ball (half_le_self (chart c).radius_pos.le) (by simpa [U] using hballArg)
  have hargument_eventually : ∀ᶠ y in 𝓝 e,
      endpointPowerArgument N p y ∈ (chart c).kernel.domain :=
    (endpointPowerArgument_analytic N p hleft hright).continuousAt.tendsto.eventually
      ((chart c).kernel.domain_open.mem_nhds hdomE)
  have hpath_eventually : ∀ᶠ y in 𝓝 e,
      y ∈ G.room ∧ ∀ s ∈ Icc (0 : ℝ) (G.time y),
        Fin.append p (planeCoordinates (G.flow y s)) ∈ P.region := by
    filter_upwards [G.room_open.mem_nhds G.contains] with y hy
    exact ⟨hy, fun s hs => hstay y hy s hs⟩
  have hnear : ∀ᶠ y in 𝓝 e,
      y ∈ G.room ∧
        (∀ s ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y s)) ∈ P.region) ∧
        endpointPowerArgument N p y ∈ (chart c).kernel.domain := by
    filter_upwards [hpath_eventually, hargument_eventually] with y hy hz
    exact ⟨hy.1, hy.2, hz⟩
  have hfield : (chart c).kernel.field =
      fun y =>
        passageSlope (Fin.init y.1) *
          (passageFinish (Fin.init y.1) - passageStart (Fin.init y.1)) *
          Real.rpow (Real.exp (logSegment
            (passageStart (Fin.init y.1))
            (passageFinish (Fin.init y.1))
            y.2.1)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (passageCoeff (Fin.init y.1))
              (passageStart (Fin.init y.1))
              (passageFinish (Fin.init y.1))
              y.2.1)
            y.2.2 := (chart c).field_eq
  have hinput : (chart c).kernel.input =
      fun q => q (Fin.last (N.profiles.count + 3)) := (chart c).input_eq
  obtain ⟨tied⟩ := exists_power_equal_end_tied_identity N p G hleftFlow hrecovery hzero
    hleft hright (chart c).kernel c.1 (chart c).radius (chart c).radius_pos
    (chart c).domain_eq (chart c).extension hfield hinput hnear coefficient amplitude
    (fun _ => rfl) rfl chartRoom hchartOpen heC hclockL hstateL hclockR hstateR heBase
  exact ⟨c, hct, ⟨⟨G, hduration, hfollows, tied⟩⟩⟩

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.powerArgument_eq_passage
#print axioms Hilbert16.BoxKernels.exists_power_equal_end_kernel_chart
#print axioms Hilbert16.BoxKernels.exists_finite_power_equal_end_letter
