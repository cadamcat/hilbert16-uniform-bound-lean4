import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.MarkEvaluation
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldDemands
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.PrefixSupport
/-! # The sheets at the real ray are read

At a real point of the first band the evaluated logarithms of the new test give a sheet of the graph. Above it the sheets have trials
through them. The served tests over one real point have one real value there, and they drift from it at most linearly in the height.
So this value is the value of the sheet at the real point, and the served tests run through it. The bounds of the sheets and the
closeness of the equations pass to the real point.
Source: `03-separation.tex:276–277`; `04-calculus.tex:46–77,95–127,233–241,675–687,839–869,905–977`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

private theorem rise_re (sign : Bool) (t ε : ℝ) : (atHeight sign t ε).re = t := by
  cases sign <;> simp [atHeight, lateralSign]

private theorem rise_height (sign : Bool) (t ε : ℝ) : signedHeight sign (atHeight sign t ε) = ε := by
  cases sign <;> simp [atHeight, signedHeight, lateralSign]

private theorem rise_abs (sign : Bool) (t ε : ℝ) : |(atHeight sign t ε).im| = |ε| := by
  cases sign <;> simp [atHeight, lateralSign]

private theorem rise_tendsto (sign : Bool) (t : ℝ) : Tendsto (atHeight sign t) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
  have cont : Continuous (atHeight sign t) := by unfold atHeight; fun_prop
  have := cont.tendsto 0
  rw [show atHeight sign t 0 = (t : ℂ) by simp [atHeight]] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The points just above a real point of a first room lie below its side. -/
private theorem rise_below {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m} {t : ℝ}
    (ht : (t : ℂ) ∈ (G.room sign j).domain) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), atHeight sign t ε ∈ (G.room sign j).belowSide := by
  have start : (G.room sign j).start < t := by simpa using ht.1
  have order := (G.room sign j).ordered t start
  have collar := (G.room sign j).collar_small t start
  have width := (G.room sign j).collar_positive t start
  have side := (G.room sign j).side_positive t start
  have low : (G.room sign j).lower t < 0 := by
    have := ht.2.1
    simpa [signedHeight] using this
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < (G.room sign j).good t from collar.1))] with ε pos small
  have pos' : 0 < ε := pos
  refine ⟨⟨by rw [rise_re]; exact start, ?_, ?_⟩, ?_⟩ <;> rw [rise_height, rise_re] <;> linarith [order.2.1, order.2.2]

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

/-- The derivatives of a sheet are continuous on its domain. -/
theorem sheet_jet_continuous {H : LiftedVectorFunction G.Lift (n + k) q} {r : H.Representative} {y : ComplexSpace (n + k)}
    (hy : y ∈ H.domain r) (w : List (ComplexDerivativeSlot (n + k))) : ContinuousAt (complexVectorJet w (H.value r)) y := by
  refine continuousAt_pi.mpr fun l => ?_
  have smooth : SmoothAt (fun y => H.value r y l) y := contDiffAt_pi.mp ((H.smooth r).contDiffAt ((H.domain_open r).mem_nhds hy)) l
  exact (smooth.jet w).continuousAt

/-- The closeness of the equations passes to a limit point. Source: `04-calculus.tex:839–869`. -/
theorem EquationsClose.limit {sign : Bool} {j : Fin m} {L : Tag} {x : ComplexSpace ((n + q) + k)} {l : Filter ℝ} [l.NeBot]
    {f : ℝ → ComplexSpace ((n + q) + k)} (tends : Tendsto f l (𝓝 x)) (close : ∀ᶠ ε in l, EquationsClose P J sign j L (f ε)) :
    EquationsClose P J sign j L x := by
  intro e
  let Φ : ComplexSpace ((n + q) + k) → ComplexSpace q := fun X c => ((P.equation c).raw sign ⟨j.castSucc, 0⟩).value (e c).representative X
  have smooth : ContDiffAt ℝ (⊤ : ℕ∞) Φ x := contDiffAt_pi.mpr fun c => LiftedBound.smooth_value _ (e c)
  have deriv : ContinuousAt (fderiv ℝ Φ) x := (smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt
  have cont : ContinuousAt (fun X => ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp
      ((fderiv ℝ Φ X).comp (unknownInclusion n k q))‖) x :=
    (continuousAt_const.sub (continuousAt_const.clm_comp (deriv.clm_comp continuousAt_const))).norm
  have inside : ∀ᶠ X in 𝓝 x, ∀ c, X ∈ ((P.equation c).raw sign ⟨j.castSucc, 0⟩).domain (e c).representative :=
    eventually_all.mpr fun c => (((P.equation c).raw sign ⟨j.castSucc, 0⟩).domain_open _).mem_nhds (e c).contains
  refine le_of_tendsto (cont.tendsto.comp tends) ?_
  filter_upwards [close, tends.eventually inside] with ε near dom
  exact near fun c => ⟨(e c).representative, dom c, (e c).same_lift⟩

namespace SheetService

variable {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

/-- The ordinary value of a served test at the real point below its trial. Source: `04-calculus.tex:675–687,795–811`. -/
theorem real_value (X : SheetService G V mark branch J ρ O A N) (a : X.Index) (first : (X.trials.band a).val = 0) :
    (X.serving.actual.test a).ordinary.value ((X.trials.point a).re : ℂ) = fun l =>
      ((Fin.append ((A.test (X.member a)).ordinary.real_reference (X.trials.point a).re)
        (branch (packetRealSourcePath (A.test (X.member a)) (X.trials.point a).re)) : Space (n + q)) l : ℂ) := by
  have room := (real_below (X.serving.actual.test a) first (X.serving.usable a).1.1).1
  rw [(X.serving.actual.test a).ordinary.real_agreement _ ((X.serving.actual.test a).room_ordinary_range room).1, X.serving.ordinary a,
    X.trials.tests.test_reference, X.column a]

/-- At the real points of the first band the sheets are read, beyond one level.
Source: `03-separation.tex:276–277`; `04-calculus.tex:46–77,95–127,233–241,675–687,839–869,905–977`. -/
theorem exists_ray_read (X : SheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (rooms : A.InAngularRooms) (order : m + 3 ≤ c.taylorOrder)
    {t t₀ : Finset (OldItem m q)} {H : RateThreshold m} {size size₀ : ι → Bool → Fin m → ℂ → ℝ} {K K₀ p p₀ c₀ η : ℝ} (K0 : 0 < K₀)
    (p0 : 0 < p₀) (η0 : 0 < η) (placed : X.Placed symbols A₀ clean t N H size K p) (placed₀ : X.Placed symbols A₀ clean t₀ 0 H size₀ K₀ p₀)
    (equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t₀) (regular : RegularBelow S J c₀ η) :
    ∃ L, ∀ (K' : PacketCore G.Lift F n b) (seed : ∀ i, PacketFlagEvaluation K' (A.test i)),
      (∀ sign j l, K'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      ∀ i sign (j : Fin m) (x : ℝ), j.val = 0 → (x : ℂ) ∈ ((A.test i).geometry.room sign j).domain →
        X.far.Ready (A.test i).path x → H.Ready (A.test i).path x → Far (A.test i).path L x →
        (∀ l, SameGermAt (K'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input x)) →
        SheetRead symbols A₀ clean t N c₀ (max 1 X.size) (size i sign j x)
          (K * defectSize ((A.test i).geometry.determination sign j) j p x) sign j.castSucc (mark (A.test i).path.freeLog sign j)
          ((A.test i).input x) := by
  obtain ⟨L, small⟩ := exists_defects_small A rooms order p0 (div_pos η0 K0)
  refine ⟨L, fun K' seed logs i sign j x first room ready ready' far germ => ?_⟩
  obtain ⟨s⟩ := exists_sheet_at (seed i) logs room (germ j)
  let D := G.atDepth sign j.castSucc
  let r := s.representative
  let ζ : ℝ → ℂ := atHeight sign x
  -- the inputs near the real point
  have cont : ContinuousAt (A.test i).input (x : ℂ) :=
    (Hilbert16.PacketCalculus.PacketTest.input_analyticAt (A.test i) (room_mem room).1 (room_mem room).2).continuousAt
  have inputs : Tendsto (fun ε => (A.test i).input (ζ ε)) (𝓝[>] 0) (𝓝 ((A.test i).input x)) := cont.tendsto.comp (rise_tendsto sign x)
  have graph : ContinuousAt (D.graphInput r) ((A.test i).input x) :=
    (D.graphInput_smooth r).continuousOn.continuousAt ((D.domain_open r).mem_nhds s.contains)
  have outputs : Tendsto (fun ε => D.graphInput r ((A.test i).input (ζ ε))) (𝓝[>] 0) (𝓝 (D.graphInput r ((A.test i).input x))) :=
    graph.tendsto.comp inputs
  have dom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (A.test i).input (ζ ε) ∈ D.domain r := inputs.eventually ((D.domain_open r).mem_nhds s.contains)
  -- the sheets above it, with their trials
  have above : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N + 1 → ‖complexVectorJet w (D.value r) ((A.test i).input (ζ ε))‖ ≤ X.size) ∧
      EquationsClose P J sign j (V.mark (A.test i).path.freeLog sign j) (D.graphInput r ((A.test i).input (ζ ε))) ∧
      ∃ a, X.member a = i ∧ X.trials.sign a = sign ∧ X.trials.band a = j ∧ X.trials.point a = ζ ε ∧
        X.trials.input a = D.graphInput r ((A.test i).input (ζ ε)) := by
    filter_upwards [self_mem_nhdsWithin, rise_below (A.test i).geometry room, dom] with ε pos below hr
    obtain ⟨s', jets, close, a, hi, hs, hj, hz, input⟩ := X.sheet i sign j (ζ ε) below (by rw [rise_height]; exact pos) (by rw [rise_re]; exact ready)
    have lifts : D.tag s'.representative = D.tag r := s'.same_lift.trans s.same_lift.symm
    have near : D.value s'.representative =ᶠ[𝓝 ((A.test i).input (ζ ε))] D.value r := by
      filter_upwards [((D.domain_open s'.representative).inter (D.domain_open r)).mem_nhds ⟨s'.contains, hr⟩] with y hy
      exact D.overlap _ _ lifts hy
    have point : D.graphInput s'.representative ((A.test i).input (ζ ε)) = D.graphInput r ((A.test i).input (ζ ε)) :=
      (graphInput_germ lifts s'.contains hr).eq_of_nhds
    refine ⟨fun w hw => ?_, ?_, a, hi, hs, hj, hz, input.trans point⟩
    · have same : complexVectorJet w (D.value r) ((A.test i).input (ζ ε)) = complexVectorJet w (D.value s'.representative) ((A.test i).input (ζ ε)) :=
        funext fun l => (jet_congr (near.symm.mono fun y hy => congrFun hy l) w).eq_of_nhds
      rw [same]
      exact jets w hw
    · rw [← point]
      exact close
  have jets : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N + 1 → ‖complexVectorJet w (D.value r) ((A.test i).input x)‖ ≤ X.size := by
    intro w hw
    exact le_of_tendsto ((sheet_jet_continuous s.contains w).tendsto.comp inputs).norm (above.mono fun ε h => h.1 w hw)
  have close := EquationsClose.limit outputs (above.mono fun ε h => h.2.1)
  -- the real value of the sheet is the common real value of the served tests
  let X₀ : Space (n + q) := Fin.append ((A.test i).ordinary.real_reference x) (branch (packetRealSourcePath (A.test i) x))
  obtain ⟨C, drift⟩ := X.serving.actual.ordinary_room_drift
  have value : ∀ l : Fin (n + q), D.graphInput r ((A.test i).input x) (Fin.castAdd k l) = (X₀ l : ℂ) := by
    intro l
    have one : Tendsto (fun ε => D.graphInput r ((A.test i).input (ζ ε)) (Fin.castAdd k l)) (𝓝[>] 0)
        (𝓝 (D.graphInput r ((A.test i).input x) (Fin.castAdd k l))) := ((continuous_apply _).tendsto _).comp outputs
    refine tendsto_nhds_unique one ?_
    have line : Tendsto (fun ε : ℝ => C * |ε|) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => C * |ε| := by fun_prop
      have h := this.tendsto 0
      simp only [abs_zero, mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ line)
    filter_upwards [above, self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds one_pos)] with ε h pos unit
    obtain ⟨_, _, a, rfl, hs, hj, hz, input⟩ := h
    have re : (X.trials.point a).re = x := by rw [hz, rise_re]
    have inside := X.serving.usable a
    have near := drift a (X.trials.sign a) (X.trials.band a) (X.trials.point a) inside.1
      ((X.serving.actual.test a).geometry_backstep.symm.le.trans (X.serving.before a).le) (by
        rw [hz, rise_abs, abs_of_pos (show (0 : ℝ) < ε from pos)]
        exact unit.le)
    have at' := (norm_le_pi_norm _ l).trans near
    have here : (X.serving.actual.test a).ordinary.value (X.trials.point a) l = D.graphInput r ((A.test (X.member a)).input (ζ ε)) (Fin.castAdd k l) := by
      rw [← input, ← X.serving.input_point a]
      exact (Fin.append_left _ _ l).symm
    have reference : (X.serving.actual.test a).ordinary.real_reference (X.trials.point a).re l = X₀ l := by
      rw [X.serving.ordinary a, X.trials.tests.test_reference, X.column a, re]
    rw [Pi.sub_apply, here, reference, hz, rise_abs] at at'
    exact at'
  -- one trial just above the point
  obtain ⟨ε, _, _, a, rfl, rfl, rfl, hz, _⟩ := above.exists
  have re : (X.trials.point a).re = x := by rw [hz, rise_re]
  subst re
  refine X.read_at rules erased placed placed₀ equations regular (Or.inr ⟨first, rfl⟩) (seed _) logs germ ready' ?_ s ?_ jets close
  · refine (mul_le_mul_of_nonneg_left (small _ _ _ _ room far) K0.le).trans_eq ?_
    field_simp
  · funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · refine Eq.trans ?_ (value l).symm
      refine (Fin.append_left _ _ l).trans ?_
      rw [X.real_value a first]
    · refine (Fin.append_right _ _ l).trans ?_
      rw [X.serving.free_log a]
      change _ = ordinaryGraphInput _ _ _
      simp only [ordinaryGraphInput, Fin.append_right, PacketTest.input]
      rfl

end SheetService

#print axioms EquationsClose.limit
#print axioms SheetService.exists_ray_read

end Hilbert16.CleanRoom.Series
