import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.ImplicitRoots.RealBranch
/-! # The room of a square inside its room over a far region

A regular real problem over a far region cuts back to the free room of the square. There the two equations
agree, so the cut problem has the same root, the same ball and the same branch. Its source is a product, and
the free factor is the far part of the free room.
Source: `04-calculus.tex:46–77,561–586,675–687,825–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- The targets of a chart enter every product of an ordinary neighbourhood and a far region, and stay in the
free room. Source: `02-flags.tex:33–71`; `04-calculus.tex:46–57,675–687`. -/
theorem targets_enter (C : PacketCore Tag F (n + q) (Fin.append b u)) {U : Set (Space n)} (opened : IsOpen U)
    (contains : b ∈ U) (T : ℝ) (Q : PacketRequest m (n + q) k (Fin.append b u)) :
    ∃ Q', Q.Refines Q' ∧ ∀ A : PacketTargets C Q', ∀ᶠ a in atTop,
      packetOrdinaryInput (eraseGraphState (A.point a)) ∈ U ∧
        packetFreeInput (eraseGraphState (A.point a)) ∈ C.freeDomain ∩ farFree F T := by
  let ordinary : Space (n + q) → Space n := fun x j => x (Fin.castAdd q j)
  have openO : IsOpen (ordinary ⁻¹' U) := opened.preimage (by unfold ordinary; fun_prop)
  have baseO : Fin.append b u ∈ ordinary ⁻¹' U := by
    change ordinary (Fin.append b u) ∈ U
    simpa only [ordinary, Fin.append_left] using contains
  obtain ⟨Q', refines, selected⟩ :=
    Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood Q _ openO baseO
  refine ⟨Q', refines, fun A => ?_⟩
  filter_upwards [saturated_farFree A.flag_saturated T] with a far
  have first : packetOrdinaryInput (eraseGraphState (A.point a)) = ordinary (packetOrdinaryInput (A.point a)) := by
    funext j
    simp only [packetOrdinaryInput, eraseGraphState, ordinary, Fin.append_left]
  have second : packetFreeInput (eraseGraphState (A.point a)) = packetFreeInput (A.point a) := by
    funext j
    simp only [packetFreeInput, eraseGraphState, Fin.append_right]
  refine ⟨first.symm ▸ selected _ (A.ordinary_range a), second.symm ▸ ⟨?_, ?_⟩⟩
  · exact ((C.real_domain_product _).mp (A.point_admissible a)).2
  · have same : packetFreeInput (A.point a) = fun l => A.flag.scale a (F.freeNode l) := by
      funext l
      exact A.point_natAdd_eq_scale a l
    rwa [same]

/-- A regular problem over a far region cuts back to the far part of the free room of its square, with the
same root, ball and branch. Source: `04-calculus.tex:46–77,561–586,675–687,825–855`. -/
theorem exists_actualRoom {W : WideChart S.context} (X : WideSquare S W) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) (linear : room.problem.linearization = squareRealLinearization P)
    {V : Set (Space n)} (openV : IsOpen V) (baseV : b ∈ V) {T : ℝ} (nonneg : 0 ≤ T)
    (near : ∀ c ∈ V, ∀ x ∈ closedBall u room.problem.radius, Fin.append c x ∈
      S.context.ordinaryDomain ∩ ⋂ i, (S.tuple.core i).ordinaryDomain)
    (source : productSet V (farFree F T) ⊆ room.problem.sourceDomain)
    {D : Set (Space n)} (openD : IsOpen D) (baseD : b ∈ D) :
    ∃ (R : PacketRealImplicitRoom S) (B' : RealOrdinaryBranch R.problem) (G : GraphProductRoom R D),
      R.problem.radius = room.problem.radius ∧
      R.problem.sourceDomain = productSet V (S.context.freeDomain ∩ farFree F T) ∧
      G.ordinary = V ∩ D ∧ G.free = S.context.freeDomain ∩ farFree F T ∧
      ∀ y ∈ R.problem.sourceDomain, B'.value y = B.value y := by
  classical
  let free := S.context.freeDomain ∩ farFree F T
  have openFree : IsOpen free := S.context.freeDomain_open.inter (isOpen_farFree F T)
  let U := ball (Fin.append b u) X.radius
  let W₀ : Set (Space ((n + q) + k)) :=
    (S.context.realDomain ∩ ⋂ i, (S.tuple.core i).realDomain) ∩ productSet U (farFree F X.level)
  have openW₀ : IsOpen W₀ := (S.context.realDomain_open.inter
    (isOpen_iInter_of_finite fun i => (S.tuple.core i).realDomain_open)).inter
      (productSet_open _ _ isOpen_ball (isOpen_farFree F X.level))
  let O : Set (Space ((n + k) + q)) := squareRealProjection n k q ⁻¹' W₀
  have openO : IsOpen O := openW₀.preimage (squareRealProjection n k q).continuous
  have member (y : Space (n + k)) (hy : y ∈ productSet V free) (x : Space q)
      (hx : x ∈ closedBall u room.problem.radius) : Fin.append y x ∈ O := by
    have ordinary := near _ hy.1 x hx
    have wide : realOrdinaryGraphInput y x ∈ X.square.context.realDomain :=
      room.context_room y (source ⟨hy.1, hy.2.2⟩) x hx
    rw [X.context] at wide
    change squareRealProjection n k q (Fin.append y x) ∈ W₀
    rw [squareRealProjection_append]
    have split : packetOrdinaryInput (realOrdinaryGraphInput y x) = Fin.append (fun j => y (Fin.castAdd k j)) x :=
      funext fun j => Fin.append_left _ _ _
    refine ⟨⟨(S.context.real_domain_product _).mpr ⟨?_, ?_⟩, mem_iInter.mpr fun i =>
      ((S.tuple.core i).real_domain_product _).mpr ⟨?_, ?_⟩⟩, wide⟩
    · exact (congrArg (fun w => w ∈ S.context.ordinaryDomain) split).mpr ordinary.1
    · simpa only [realOrdinaryGraphInput, packetFreeInput, Fin.append_right] using hy.2.1
    · exact (congrArg (fun w => w ∈ (S.tuple.core i).ordinaryDomain) split).mpr (mem_iInter.mp ordinary.2 i)
    · rw [S.tuple.free_domain i]
      simpa only [realOrdinaryGraphInput, packetFreeInput, Fin.append_right] using hy.2.1
  have agree (z : Space ((n + k) + q)) (hz : z ∈ O) : S.equation z = room.problem.equation z := by
    rw [room.actual_equation]
    have split : Fin.append (fun j => z (Fin.castAdd q j)) (fun j => z (Fin.natAdd (n + k) j)) = z :=
      Fin.append_castAdd_natAdd
    have place : squareRealProjection n k q z =
        realOrdinaryGraphInput (fun j => z (Fin.castAdd q j)) (fun j => z (Fin.natAdd (n + k) j)) := by
      rw [← squareRealProjection_append, split]
    change squareRealProjection n k q z ∈ W₀ at hz
    rw [place] at hz
    funext i
    exact congrArg Complex.re (X.agrees i _ hz.2 hz.1.1 (mem_iInter.mp hz.1.2 i)).symm
  have germ (y : Space (n + k)) (hy : y ∈ productSet V free) (x : Space q)
      (hx : x ∈ closedBall u room.problem.radius) :
      (fun v => S.equation (Fin.append y v)) =ᶠ[𝓝 x] fun v => room.problem.equation (Fin.append y v) := by
    have insert : Continuous fun v : Space q => (Fin.append y v : Space ((n + k) + q)) := by fun_prop
    filter_upwards [(openO.preimage insert).mem_nhds (member y hy x hx)] with v hv
    exact agree _ hv
  have center : u ∈ closedBall u room.problem.radius := mem_closedBall_self room.problem.radius_positive.le
  have wideSource : productSet V free ⊆ room.problem.sourceDomain := fun y hy => source ⟨hy.1, hy.2.2⟩
  have sourceOpen : IsOpen (productSet V free) := productSet_open _ _ openV openFree
  -- the selected regime supplies the anchor
  obtain ⟨a, enter⟩ := (S.contextData.regime.ordinary_converges.eventually
    (((openV.preimage (by fun_prop : Continuous fun (x : Space (n + q)) (j : Fin n) => x (Fin.castAdd q j))).mem_nhds
      (show (fun j => Fin.append b u (Fin.castAdd q j)) ∈ V by simpa only [Fin.append_left] using baseV)))).and
    (saturated_farFree S.contextData.regime.flag_saturated T) |>.exists
  have anchored : eraseGraphState (S.contextData.regime.point a) ∈ productSet V free := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [eraseGraphState, Fin.append_left] using enter.1
    · simpa only [eraseGraphState, Fin.append_right] using
        ((S.context.real_domain_product _).mp (S.contextData.regime.admissible a)).2
    · have same : (fun l => S.contextData.regime.flag.scale a (F.freeNode l)) =
          fun l => eraseGraphState (S.contextData.regime.point a) (Fin.natAdd n l) := by
        funext l
        rw [S.contextData.regime.flag_scale]
        simpa only [eraseGraphState, Fin.append_right] using
          Hilbert16.EliminationCharts.packet_real_free_scale S.context (S.contextData.regime.admissible a) l
      exact same ▸ enter.2
  let problem : RealRegularImplicitProblem (n + k) q := {
    sourceDomain := productSet V free
    source_open := sourceOpen
    sourcePoint := eraseGraphState (S.contextData.regime.point a)
    source_contains := anchored
    root := u
    radius := room.problem.radius
    radius_positive := room.problem.radius_positive
    equation := S.equation
    ambient := O
    ambient_open := openO
    analytic := fun z hz => squareRealEquation_analytic S z hz.1
    full_room := member
    linearization := room.problem.linearization
    derivative_close := fun y hy x hx => by
      rw [(germ y hy x hx).fderiv_eq]
      exact room.problem.derivative_close y (wideSource hy) x (by rwa [room.root_eq])
    residual_small := fun y hy => by
      have h := room.problem.residual_small y (wideSource hy)
      rw [room.root_eq] at h
      rwa [agree _ (member y hy u center)] }
  let R : PacketRealImplicitRoom S := {
    problem := problem
    root_eq := rfl
    actual_equation := rfl
    limiting_linearization := by
      change room.problem.linearization.toContinuousLinearMap = _
      rw [linear]
      rfl
    context_room := fun y hy x hx => by
      have h : squareRealProjection n k q (Fin.append y x) ∈ W₀ := member y hy x hx
      rw [squareRealProjection_append] at h
      exact h.1.1
    equation_room := fun y hy x hx i => by
      have h : squareRealProjection n k q (Fin.append y x) ∈ W₀ := member y hy x hx
      rw [squareRealProjection_append] at h
      exact mem_iInter.mp h.1.2 i
    cofinal := fun Q => targets_enter S.context openV baseV T Q
    anchorIndex := a
    anchor := rfl }
  obtain ⟨B'⟩ := Packages.real_regular_implicit_branch_proof R.problem
  let G : GraphProductRoom R D := {
    ordinary := V ∩ D
    free := free
    ordinary_open := openV.inter openD
    contains := ⟨baseV, baseD⟩
    inside := inter_subset_right
    free_open := openFree
    source := fun y hy hw => ⟨hy.1, hw⟩
    cofinal := fun Q => targets_enter S.context (openV.inter openD) ⟨baseV, baseD⟩ T Q }
  refine ⟨R, B', G, rfl, rfl, rfl, rfl, fun y hy => ?_⟩
  have old := wideSource hy
  have inside : B.value y ∈ closedBall u room.problem.radius := room.root_room B old
  refine (B'.unique y hy (B.value y) inside ?_).symm
  change S.equation (Fin.append y (B.value y)) = 0
  rw [agree _ (member y hy _ inside)]
  exact B.equation y old

#print axioms targets_enter
#print axioms exists_actualRoom

end Hilbert16.CleanRoom
