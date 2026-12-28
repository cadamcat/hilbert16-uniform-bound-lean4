import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.CoefficientIdentity
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedFrameBackgrounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
/-! # Identity transitions of a polynomial packet

A polynomial in packets which do not use a node has an identity transition
there, on every test of its own plan and of its own histories. Below the last
band the raw function of the zero child is that of the parent. At the last band
the plan keeps the ordinary values in a ball inside the domain of the terminal
coefficient, and the identity theorem on that ball gives the equality.
Source: `04-calculus.tex:46–77,95–109,245–313,1109–1113,1133–1136`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.PacketCalculus

open Filter Set Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.OneRateLayers
open Hilbert16.CleanRoom Hilbert16.CleanRoom.Refinement Hilbert16.PacketCalculus.SourceAlgebra
open scoped Topology

variable {Tag : Type} {m₀ m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {O : Set (ComplexSpace n)}

private theorem castLeaf_zero_child (j : Fin m) (α : Space j.val) (final : j.val + 1 = m) :
    castLeaf (PacketLabel.child j α 0) final = zeroExtension j α := by
  funext i
  change (Fin.snoc α 0 : Space (j.val + 1)) (Fin.cast final.symm i) = zeroExtension j α i
  by_cases early : i.val < j.val
  · have index : Fin.cast final.symm i = (⟨i.val,early⟩ : Fin j.val).castSucc := Fin.ext rfl
    rw [index,Fin.snoc_castSucc]
    simp [zeroExtension,early]
  · have index : Fin.cast final.symm i = Fin.last j.val := Fin.ext (by have := i.isLt; simp; omega)
    rw [index,Fin.snoc_last]
    simp [zeroExtension,early]

/-- The identity transition of a polynomial packet at one point.
Source: `04-calculus.tex:95–109,245–313,1109–1113`. -/
theorem polyOrdinary_unusedSeam (A : PacketTuple C s) (p : PacketPolynomial s) (openO : IsOpen O) {j : Fin m}
    (h : UnusedFamily (polyOrdinaryTerminalCore A p).coefficientFamily O j) (sign : Bool) (α : Space j.val)
    {x : ComplexSpace (n + k)} (inside : ordinaryProjection x ∈ O)
    (last : ∀ final : j.val + 1 = m, (0 : ℝ) ∈ (polyOrdinaryTerminalCore A p).tree.children sign j α →
      ∃ V : Set (ComplexSpace n), IsOpen V ∧ IsPreconnected V ∧ complexify b ∈ V ∧ ordinaryProjection x ∈ V ∧ V ⊆ O ∧
        V ⊆ (polyTerminalCoefficient A p sign (castLeaf (PacketLabel.child j α 0) final)).domain)
    {u v : Tag} (left : RepresentativeAt ((polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc,α⟩) u x)
    (right : RepresentativeAt ((polyOrdinaryTerminalCore A p).raw sign (PacketLabel.child j α 0)) v x) :
    UnusedSeam (polyOrdinaryTerminalCore A p).toPacketAtlas j α sign x u v := by
  have nearLeft := ((((polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc,α⟩).domain_open
    left.representative).eventually_mem left.contains)
  have nearRight := ((((polyOrdinaryTerminalCore A p).raw sign (PacketLabel.child j α 0)).domain_open
    right.representative).eventually_mem right.contains)
  have near {V : Set (ComplexSpace n)} (open_ : IsOpen V) (hx : ordinaryProjection x ∈ V) :
      ∀ᶠ y in 𝓝 x, ordinaryProjection y ∈ V :=
    (open_.preimage (ordinaryProjectionCLM n k).continuous).eventually_mem hx
  refine ⟨left,right,?_⟩
  change ∀ᶠ y in 𝓝 x, ((polyOrdinaryTerminalCore A p).raw sign (PacketLabel.child j α 0)).value right.representative y =
    ((polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc,α⟩).value left.representative y
  by_cases final : j.val + 1 = m
  · by_cases zero : (0 : ℝ) ∈ (polyOrdinaryTerminalCore A p).tree.children sign j α
    · obtain ⟨V,openV,connected,germ,hx,insideO,insideC⟩ := last final zero
      obtain ⟨Λ,domainΛ,readΛ⟩ := h.last final sign α
      have labels : PacketLabel.child j α 0 = PacketLabel.leaf m (castLeaf (PacketLabel.child j α 0) final) :=
        packetLabel_eq_leaf' _ final
      have childValue : ∀ (r : ((polyOrdinaryTerminalCore A p).raw sign (PacketLabel.child j α 0)).Representative) y,
          ((polyOrdinaryTerminalCore A p).raw sign (PacketLabel.child j α 0)).value r y =
            (polyTerminalCoefficient A p sign (castLeaf (PacketLabel.child j α 0) final)).value (ordinaryProjection y) := by
        generalize castLeaf (PacketLabel.child j α 0) final = ν at labels
        rw [labels]
        change ∀ (r : (polyOrdinaryTerminalRaw A p sign (PacketLabel.leaf m ν)).Representative) y,
          (polyOrdinaryTerminalRaw A p sign (PacketLabel.leaf m ν)).value r y = _
        rw [polyOrdinaryTerminalRaw_leaf]
        exact fun _ _ => rfl
      have agree : EqOn (polyTerminalCoefficient A p sign (castLeaf (PacketLabel.child j α 0) final)).value Λ.value V := by
        have germs : ((fun t : Space n => Λ.value (complexify t)) : Germ (𝓝 b) ℂ) =
            ((polyRawFamily A p).tree.array sign).coeff
              (exponentOfCoordinates m (castLeaf (PacketLabel.child j α 0) final)) := by
          rw [castLeaf_zero_child]
          exact Λ.coefficient_germ
        exact AdditiveA.ordinaryCoefficient_eqOn_of_realGerm _ openV connected germ (insideO.trans domainΛ) insideC
          Λ.analytic germs
      filter_upwards [nearLeft,near openV hx] with y hl hy
      rw [childValue,agree hy]
      exact (readΛ left.representative y hl (insideO hy)).symm
    · filter_upwards [nearLeft,nearRight,near openO inside] with y hl hr hy
      have gone := (polyOrdinaryTerminalCore A p).absent_raw sign j α 0 zero right.representative y hr
      exact gone.trans (h.missing sign α zero left.representative y hl hy).symm
  · have later : j.val + 1 < m := lt_of_le_of_ne j.isLt final
    have key := h.child later sign (Fin.snoc α 0 : Space (j.val + 1))
    rw [Fin.init_snoc] at key
    filter_upwards [nearLeft,nearRight,near openO inside] with y hl hr hy
    exact (key left.representative right.representative y hl hr hy).trans
      (ite_eq_left (Fin.snoc_last (α := fun _ => ℝ) (0 : ℝ) α))

section Prepared

variable (A : PacketTuple C s) (p : PacketPolynomial s)

/-- The room of a source request lies in a ball inside the domain of every
terminal coefficient asked by its own transitions.
Source: `04-calculus.tex:46–49,95–109,280–304`. -/
theorem polySource_terminal_ball (S : PacketRequest m n k b) :
    ∃ ρ : ℝ, 0 < ρ ∧ (polyOrdinarySourceRequest A p (polyTransitionClosure A p S)).ordinary.larger ⊆
        Metric.ball (complexify b) ρ ∧
      ∀ t ∈ S.transitions, ∀ final : t.band.val + 1 = m,
        (0 : ℝ) ∈ (polyOrdinaryTerminalCore A p).tree.children t.sign t.band t.prefixValues →
          Metric.ball (complexify b) ρ ⊆
            (polyTerminalCoefficient A p t.sign (castLeaf (PacketLabel.child t.band t.prefixValues 0) final)).domain := by
  let Rc := polyTransitionClosure A p S
  have positive := polySourceRadius_pos A p Rc
  refine ⟨2 * polySourceRadius A p Rc,by linarith,?_,fun t ht final zero => ?_⟩
  · exact Set.inter_subset_right
  · refine Metric.ball_subset_closedBall.trans (closedBall_polySourceRadius_subset A p Rc ?_)
    refine List.mem_append_right _ (List.mem_map_of_mem
      (f := fun x : PacketPolynomial s × Bool × Space m => (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain)
      (a := (p,t.sign,castLeaf (PacketLabel.child t.band t.prefixValues 0) final)) ?_)
    refine List.mem_flatMap.mpr ⟨t,ht,?_⟩
    rw [dite_eq_left final]
    refine List.mem_flatMap.mpr ⟨(p,t.prefixValues,t.budget),polyTransitionSources_self A p t.sign t.band _ _,?_⟩
    refine List.mem_map.mpr ⟨0,Finset.mem_toList.mpr ?_,rfl⟩
    exact ((sourcePrefixTruncation _ t.sign t.band t.prefixValues t.budget).exact_terms 0).mpr
      ⟨zero,sourcePrefixTruncation_positive _ _ _ _ _⟩

end Prepared

section Datum

variable {C : PacketCore (FlagLift F) F n b} {D : RealFlagCoordinates F n b} {ρ : ℝ}

/-- Every evaluation of a polynomial packet, on a request with the transitions
of a given one and a room inside the polynomial source of that one, has
identity transitions at the unused nodes. Guards may be added to the packet.
Source: `04-calculus.tex:46–77,95–109,1109–1113,1133–1136`. -/
theorem polySource_unused (A : PacketTuple C s) (p : PacketPolynomial s) (node : Fin m₀ ↪o Fin m)
    {K : PacketCore (FlagLift F) F n b} (same : K.toPacketAtlas = (polyOrdinaryTerminalCore A p).toPacketAtlas)
    (frame : RootFrame D K) (operands : ∀ i, RawUnused node (A.core i).coefficientFamily (Metric.ball (complexify b) ρ))
    {S W : PacketRequest m n k b} (transitions : W.transitions = S.transitions)
    (room : W.ordinary.larger ⊆ (polyOrdinarySourceRequest A p (polyTransitionClosure A p S)).ordinary.larger)
    {T : PacketTest F n b W} (inside : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ Metric.ball (complexify b) ρ)
    (Ev : PacketEvaluation K T) : Unused node Ev := by
  refine Unused.of_frame_and_raw node frame Ev fun a ha inserted z hz parentDomain childDomain => ?_
  have inRoom : z ∈ (T.geometry.room a.sign a.band).domain := T.admittedRegion_subset_domain _ _ _ _ hz
  have value : ordinaryProjection (T.input z) = T.ordinary.value z := ordinaryProjection_test_input T z
  have left : Nonempty (RepresentativeAt (K.toPacketAtlas.raw a.sign ⟨a.band.castSucc,a.prefixValues⟩)
      (Ev.lift a.sign a.band) (T.input z)) := by
    have read := (Ev.raw a.sign ⟨a.band.castSucc,a.prefixValues⟩).sample_representative parentDomain
    rw [Ev.raw_lift] at read
    exact ⟨read.choose⟩
  have right : Nonempty (RepresentativeAt (K.toPacketAtlas.raw a.sign (PacketLabel.child a.band a.prefixValues 0))
      (Ev.raw a.sign (PacketLabel.child a.band a.prefixValues 0)).lift (T.input z)) :=
    ⟨((Ev.raw a.sign (PacketLabel.child a.band a.prefixValues 0)).sample_representative childDomain).choose⟩
  generalize (Ev.raw a.sign (PacketLabel.child a.band a.prefixValues 0)).lift = v at right ⊢
  rw [same] at left right ⊢
  obtain ⟨left⟩ := left
  obtain ⟨right⟩ := right
  have ball : ordinaryProjection (T.input z) ∈ Metric.ball (complexify b) ρ := value ▸ inside _ _ z inRoom
  have positive : 0 < ρ := (dist_nonneg).trans_lt (Metric.mem_ball.mp ball)
  refine polyOrdinary_unusedSeam A p Metric.isOpen_ball
    (polyOrdinaryTerminalCore_unused A (fun i => operands i _ inserted) p)
    a.sign a.prefixValues ball (fun final zero => ?_) left right
  obtain ⟨σ,positiveσ,larger,domains⟩ := polySource_terminal_ball A p S
  have inσ : ordinaryProjection (T.input z) ∈ Metric.ball (complexify b) σ :=
    value ▸ larger (room (T.room_ordinary_range inRoom).2)
  refine ⟨Metric.ball (complexify b) (min ρ σ),Metric.isOpen_ball,(convex_ball _ _).isPreconnected,
    Metric.mem_ball_self (lt_min positive positiveσ),?_,Metric.ball_subset_ball (min_le_left _ _),
    (Metric.ball_subset_ball (min_le_right _ _)).trans (domains a (transitions ▸ ha) final zero)⟩
  exact Metric.mem_ball.mpr (lt_min (Metric.mem_ball.mp ball) (Metric.mem_ball.mp inσ))

/-- On a chart frame the ordinary values of a test lie in the chart.
Source: `04-calculus.tex:141–158`. -/
theorem test_ordinary_in_frame {K : PacketCore (FlagLift F) F n b} {E : FlagChartExtension D} {reg : FlagChartRegular E}
    (atlas : HEq K.backgroundAtlas (flagFrameBackgroundAtlas E reg)) {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (Ev : PacketEvaluation K T) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).domain) : T.ordinary.value z ∈ E.domain := by
  have atlas := eq_of_heq atlas
  have at_z := Ev.background_zero_prefix j sign j hz
  have read : Nonempty (RepresentativeAt ((K.backgroundAtlas j).raw sign ⟨j.castSucc,0⟩)
      (Ev.backgroundRaw j sign ⟨j.castSucc,0⟩).lift (T.input z)) := by
    obtain ⟨representative,_⟩ := (Ev.backgroundRaw j sign ⟨j.castSucc,0⟩).sample_representative at_z
    exact ⟨representative⟩
  generalize (Ev.backgroundRaw j sign ⟨j.castSucc,0⟩).lift = u at read
  rw [atlas] at read
  obtain ⟨representative⟩ := read
  have contains : complexOrdinaryPart (T.input z) ∈ E.domain := representative.contains
  have value : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext i
    simp [complexOrdinaryPart,PacketTest.input]
  exact value ▸ contains

/-- The datum of a polynomial packet has identity transitions at the unused
nodes, on all its histories and all its planned replies.
Source: `04-calculus.tex:46–77,95–109,245–313,1109–1113,1133–1136`. -/
theorem polyOrdinaryPacketData_unused (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (B : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) (node : Fin m₀ ↪o Fin m) {E : FlagChartExtension D}
    {reg : FlagChartRegular E} (frame : RootFrame D (polyOrdinaryTerminalCore A p))
    (atlas : HEq (polyOrdinaryTerminalCore A p).backgroundAtlas (flagFrameBackgroundAtlas E reg))
    (chart : E.domain ⊆ Metric.ball (complexify b) ρ)
    (operands : ∀ i, RawUnused node (A.core i).coefficientFamily (Metric.ball (complexify b) ρ)) :
    (∀ h, Unused node (((polyOrdinaryPacketData A evalMap p B reads).availability.state h).evaluation ())) ∧
      ∀ R (T : PacketTest F n b ((polyOrdinaryPacketData A evalMap p B reads).plan R).working)
        (Ev : PacketEvaluation (polyOrdinaryTerminalCore A p) T), Unused node Ev := by
  have prepared (S : PacketRequest m n k b) :
      ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare S).ordinary.larger ⊆
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p S)).ordinary.larger :=
    (commonSourcePreparation (polySourceTuple A evalMap)
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p S))).refines.2.2.2.2.2.2.2.2.2.2.2.2.1
  constructor
  · intro h
    let h' : PolyHistory A evalMap p B := h
    refine polySource_unused A p node rfl frame operands (S := polyDemand A evalMap p B h'.request)
      (W := h'.workingRequest) rfl
      (Subset.trans h'.prep_refines.2.2.2.2.2.2.2.2.2.2.2.2.1 (prepared _)) (fun sign j z hz => chart ?_) _
    exact test_ordinary_in_frame atlas (((polyOrdinaryPacketData A evalMap p B reads).availability.state h).evaluation ())
      sign j z hz
  · intro R T Ev
    let U := SourceDemand.withUniformCaps R 1 zero_lt_one
    have base : ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare (polyControlPlan A p B U).working).Refines
        (polyBaseRequest A evalMap p B U) := (polyPrepared_growthExtension_base A evalMap p B U).refines
    refine polySource_unused A p node rfl frame operands (S := (polyControlPlan A p B U).working)
      (W := ((polyOrdinaryPacketData A evalMap p B reads).plan R).working) rfl
      (fun w hw => prepared _ (base.2.2.2.2.2.2.2.2.2.2.2.2.1
        ((B.plan (SourceDemand.polyCapturedBaseRequest A evalMap p B R)).refines.2.2.2.2.2.2.2.2.2.2.2.2.1 hw)))
      (fun sign j z hz => chart (test_ordinary_in_frame atlas Ev sign j z hz)) Ev

#print axioms polyOrdinary_unusedSeam
#print axioms polySource_unused
#print axioms polyOrdinaryPacketData_unused

end Datum

end Hilbert16.PacketCalculus
