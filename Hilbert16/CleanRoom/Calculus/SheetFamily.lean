import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.CutColumns
import Hilbert16.CleanRoom.Calculus.EntireFreePath
import Hilbert16.CleanRoom.Calculus.FamilySheets
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetHeights
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.RequestRooms.AngularRooms
/-! # The graph of the recorded sheets on one family

The far targets of a family of the new chart lie on the real branch of the graph. The first-band mark of a member
is the real determination, the real branch has common jets along the member, and at each target above the real ray
the graph represents the contracted root of the old equations with the mark of the member.
Source: `04-calculus.tex:46–77,663–709,795–925`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.FlagContours (atHeight_re atHeight_im abs_atHeight_im signedHeight_atHeight)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- Close above each real time after the start there is a usable point of the first band. -/
theorem exists_usable_above {Q : PacketRequest m n k b} (T : PacketTest F n b Q) (sign : Bool) {j : Fin m}
    (first : j.val = 0) {t : ℝ} (cut : T.workingAnchor - Q.backstep < t) :
    ∃ z : ℂ, z.re = t ∧ z ∈ usablePacketBand T sign j ∧ 0 < signedHeight sign z := by
  have common : T.geometry.commonStart < t := by rwa [T.geometry_backstep]
  have past : (T.geometry.room sign j).start < t := (T.geometry.common_start sign j).trans_lt common
  obtain ⟨_, side0, upper⟩ := usable_side_positive T.geometry sign j past
  have low : (T.geometry.room sign j).lower t < 0 := by
    have h := (T.geometry.root_ray j first sign t past).2.1
    simpa [signedHeight] using h
  refine ⟨atHeight sign t ((T.geometry.room sign j).side t / 2), atHeight_re _ _ _, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩ <;>
    simp only [atHeight_re, signedHeight_atHeight] <;> linarith

namespace SheetGraph

variable (G : SheetGraph X L weight) {Q : PacketRequest m n k b} {ι : Type}

/-- The conditions on a served family: tuned free paths in the old free room, the real backgrounds of the graph,
rooms at the join angles of the request and side powers below that of the graph.
Source: `04-calculus.tex:36–57,795–811`. -/
structure Family (A : ControlledPacketTests F b Q ι) : Prop where
  tuned : ∀ i, TunedFreeRules (A.test i).path
  references : ChartReferences G.branch A
  free : OldFreePaths (system := S) A
  angular : A.InAngularRooms
  taylor : Nonempty (OrdinaryTaylorControl A Q.taylorOrder)
  powers : ∀ i, (A.test i).geometry.sidePower ≤ G.outer

/-- The real points of the box of a request lie in a given neighbourhood and in the room of the graph.
Source: `04-calculus.tex:46–50,675–687`. -/
def InBox (Q : PacketRequest m n k b) (V : Set (Space n)) : Prop :=
  ∀ x : Space n, Blueprint.complexify x ∈ Q.ordinary.larger → x ∈ V ∩ G.products.ordinary

variable {G} {A : ControlledPacketTests F b Q ι} {V : Set (Space n)}

/-- The far real inputs of a family in the box lie in the real room of the graph.
Source: `04-calculus.tex:46–77,675–687`. -/
theorem Family.exists_inside (fam : G.Family A) (fit : G.InBox Q V) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i (t : ℝ), (A.test i).workingAnchor - Q.backstep ≤ t →
      far.Ready (A.test i).path t → Blueprint.complexify ((A.test i).ordinary.real_reference t) ∈ Q.ordinary.larger →
      packetRealSourcePath (A.test i) t ∈ G.graph.realDomain ∧
        packetRealSourcePath (A.test i) t ∈ G.actual.problem.sourceDomain := by
  obtain ⟨far, common, inside⟩ := controlledFamily_farFree_closed S.contextData.regime.flag_saturated A fam.tuned
    G.level_nonneg
  refine ⟨far, common, fun i t cut ready range => ?_⟩
  have ordinary : packetOrdinaryInput (packetRealSourcePath (A.test i) t) = (A.test i).ordinary.real_reference t := by
    funext l
    simp only [packetOrdinaryInput, packetRealSourcePath, Fin.append_left]
  have free : packetFreeInput (packetRealSourcePath (A.test i) t) = pathFreePoint (A.test i).path t := by
    funext l
    simp only [packetFreeInput, packetRealSourcePath, Fin.append_right, pathFreePoint]
  have first : packetOrdinaryInput (packetRealSourcePath (A.test i) t) ∈ G.products.ordinary := by
    rw [ordinary]
    exact (fit _ range).2
  have second : packetFreeInput (packetRealSourcePath (A.test i) t) ∈ G.products.free := by
    rw [G.free]
    refine ⟨fam.free i t cut, ?_⟩
    rw [free]
    exact inside i t cut ready
  exact ⟨⟨first, second⟩, G.products.source _ first second⟩

/-- The far targets of a family above the real ray lie over the real branch. Source: `04-calculus.tex:46–77,795–849`. -/
theorem Family.exists_points (fam : G.Family A) (fit : G.InBox Q V) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ (far' : RateThreshold m) i sign (j : Fin m) z,
      z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → far.Ready (A.test i).path z.re →
      far'.Ready (A.test i).path z.re →
      Blueprint.complexify ((A.test i).ordinary.real_reference z.re) ∈ Q.ordinary.larger →
      SheetPoint G.actual W.chart G.room G.wide V A far' i sign j z := by
  obtain ⟨far, common, inside⟩ := fam.exists_inside fit
  refine ⟨far, common, fun far' i sign j z usable upward ready ready' range => ?_⟩
  let T := A.test i
  have cut : T.workingAnchor - Q.backstep < z.re := T.cut_lt_re_of_mem_room usable.1
  have source := (inside i z.re cut.le ready range).2
  have wide : ∀ y ∈ G.actual.problem.sourceDomain, y ∈ G.room.problem.sourceDomain := fun y hy => by
    rw [G.source] at hy
    exact G.wide_source ⟨hy.1, hy.2.2⟩
  refine ⟨usable, upward, ready', ⟨(fit _ range).1, wide _ source, ?_⟩, source⟩
  have continuous := (realTestPath_analyticAt_backstep T ⟨0, T.path.smallestNode.pos⟩ rfl cut).continuousAt
  filter_upwards [continuous.eventually (G.actual.problem.source_open.mem_nhds source), Ioi_mem_nhds cut] with s hs late
  rw [fam.references i s (le_of_lt late) hs, G.same _ hs]
  have solved := G.solved_inside hs
  rw [G.same _ hs] at solved
  have own : realOrdinaryGraphInput (packetRealSourcePath T s) (G.wide.value (packetRealSourcePath T s)) ∈
      S.context.realDomain := by
    rw [← G.same _ hs]
    exact G.actual.context_room _ hs _ (G.actual.root_room G.branch hs)
  exact realBackground_at W.background.symm (W.lift _ own).symm (X.inside.2.2.2 solved) own

/-- The first-band mark of a member is the real determination of the graph along the member, from the prescribed
start on. Source: `04-calculus.tex:95–109,675–687,905–922`. -/
theorem Family.exists_firstMark (fam : G.Family A) (fit : G.InBox Q V) {N broad M : ℕ} {ρ broadRadius C p : ℝ}
    (sheets : FamilySheets G.branch W.chart G.room G.wide G.centre G.old G.tag V A weight G.sidePower N broad M ρ broadRadius C p) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i sign (t : ℝ), (A.test i).workingAnchor - Q.backstep ≤ t →
      far.Ready (A.test i).path t → Blueprint.complexify ((A.test i).ordinary.real_reference t) ∈ Q.ordinary.larger →
      pathMark G.old S.context.firstBand (A.test i).path.freeLog sign S.context.firstBand =
        G.graph.realLift (packetRealSourcePath (A.test i) t) := by
  obtain ⟨far₁, common₁, inside⟩ := fam.exists_inside fit
  obtain ⟨far₂, common₂, points⟩ := fam.exists_points fit
  obtain ⟨far₃, common₃, root⟩ := sheets.root
  let far : RateThreshold m := ⟨far₁.comparisons ++ (far₂.comparisons ++ far₃.comparisons)⟩
  have common : CommonFar A far := common₁.append (common₂.append common₃)
  refine ⟨far.raise, common.raise, fun i sign t cut ready range => ?_⟩
  let T := A.test i
  obtain ⟨own, near⟩ := RateThreshold.raise_near (H := far) common T.path ready
  obtain ⟨lo, hi, hit, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  let s := (t + hi) / 2
  have after : t < s := by dsimp only [s]; linarith [hit.2]
  have ready' : far.Ready T.path s := sub ⟨hit.1.trans after, by dsimp only [s]; linarith [hit.2]⟩
  have cut' : T.workingAnchor - Q.backstep < s := cut.trans_lt after
  obtain ⟨z, re, usable, upward⟩ := exists_usable_above T sign S.context.firstBand_zero cut'
  have range' : Blueprint.complexify (T.ordinary.real_reference z.re) ∈ Q.ordinary.larger := by
    have h := T.room_ordinary_range (T.root_ray_of_cut_lt S.context.firstBand S.context.firstBand_zero sign cut')
    rw [T.ordinary.real_agreement s h.1] at h
    rw [re]
    exact h.2
  have readyZ : far.Ready T.path z.re := by rw [re]; exact ready'
  have point := points far₃ i sign S.context.firstBand z usable upward
    (fun e he => readyZ e (List.mem_append_right _ (List.mem_append_left _ he)))
    (fun e he => readyZ e (List.mem_append_right _ (List.mem_append_right _ he))) range'
  have marks := (root i sign S.context.firstBand z point).1 sign
  have source := (inside i t cut (fun e he => own e (List.mem_append_left _ he)) range).2
  rw [G.realLift_eq point.inside source] at marks
  change (G.old T.path.freeLog sign S.context.firstBand, _) = (_, none)
  exact Prod.ext marks (if_pos rfl)

/-- The real branch of the graph along a member: the first clause of the comparison contract.
Source: `04-calculus.tex:46–77,675–687,847–849`. -/
theorem Family.realClause (fam : G.Family A) (fit : G.InBox Q V) {N broad M : ℕ} {ρ broadRadius C p : ℝ}
    (sheets : FamilySheets G.branch W.chart G.room G.wide G.centre G.old G.tag V A weight G.sidePower N broad M ρ broadRadius C p)
    {D : ℝ} {small : ℝ → VanishingModulus} {farR : RateThreshold m} (commonR : CommonFar A farR) (D0 : 0 < D)
    (columns : ∀ i t, (A.test i).workingAnchor - Q.backstep ≤ t → farR.Ready (A.test i).path t →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo t (t + δ), ∀ a, 0 < a → a ≤ N → ∀ l,
        ‖realJet a (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) s‖ ≤ D ∧
        ∀ L, |t - (A.test i).path.anchor| ≤ L →
          ‖realJet a (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) s‖ ≤ (small L).value t) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i sign (t : ℝ), ChartTarget S.context.freeDomain A far i t →
      packetRealSourcePath (A.test i) t ∈ G.graph.realDomain ∧
      pathMark G.old S.context.firstBand (A.test i).path.freeLog sign S.context.firstBand =
        G.graph.realLift (packetRealSourcePath (A.test i) t) ∧
      ∀ a, a ≤ N → ∀ l : Fin q,
        ‖realJet a (fun v => ((G.branch.value (packetRealSourcePath (A.test i) v) l : ℝ) : ℂ)) t‖ ≤
            max D (‖u‖ + G.actual.problem.radius) ∧
        (0 < a → ∀ L : ℝ, |t - (A.test i).path.anchor| ≤ L →
          ‖realJet a (fun v => ((G.branch.value (packetRealSourcePath (A.test i) v) l : ℝ) : ℂ)) t‖ ≤ (small L).value t) := by
  obtain ⟨far₁, common₁, inside⟩ := fam.exists_inside fit
  obtain ⟨far₂, common₂, marks⟩ := fam.exists_firstMark fit sheets
  let far₀ : RateThreshold m := ⟨far₁.comparisons ++ farR.comparisons⟩
  have common₀ : CommonFar A far₀ := common₁.append commonR
  refine ⟨⟨far₀.raise.comparisons ++ far₂.comparisons⟩, common₀.raise.append common₂, fun i sign t target => ?_⟩
  let T := A.test i
  have cut : T.workingAnchor - Q.backstep ≤ t := target.1.1
  obtain ⟨readyRaise, ready₂⟩ := (RateThreshold.ready_append far₀.raise far₂).mp target.1.2.2
  have range : Blueprint.complexify (T.ordinary.real_reference t) ∈ Q.ordinary.larger := target.2.1
  obtain ⟨own, near⟩ : far₀.Ready T.path t ∧ ∀ᶠ s in 𝓝 t, far₀.Ready T.path s :=
    RateThreshold.raise_near (H := far₀) common₀ T.path readyRaise
  obtain ⟨own₁, ownR⟩ := (RateThreshold.ready_append far₁ farR).mp own
  obtain ⟨graphRoom, source⟩ := inside i t cut own₁ range
  refine ⟨graphRoom, marks i sign t cut ready₂ range, fun a high l => ?_⟩
  -- the branch of the graph and the wide branch agree just after the time
  obtain ⟨δ, δ0, jets⟩ := columns i t cut ownR
  obtain ⟨lo, hi, hit, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  let f : ℝ → ℂ := fun v => ((G.branch.value (packetRealSourcePath T v) l : ℝ) : ℂ)
  let δ' := min δ (hi - t)
  have δ'0 : 0 < δ' := lt_min δ0 (by linarith [hit.2])
  have along (s : ℝ) (hs : s ∈ Ioo t (t + δ')) : packetRealSourcePath T s ∈ G.actual.problem.sourceDomain ∧
      T.workingAnchor - Q.backstep < s := by
    have cut' : T.workingAnchor - Q.backstep < s := cut.trans_lt hs.1
    have ready' : far₀.Ready T.path s :=
      sub ⟨hit.1.trans hs.1, hs.2.trans_le (by linarith [min_le_right δ (hi - t)])⟩
    refine ⟨(inside i s cut'.le (fun e he => ready' e (List.mem_append_left _ he)) ?_).2, cut'⟩
    have h := T.room_ordinary_range (T.root_ray_of_cut_lt S.context.firstBand S.context.firstBand_zero true cut')
    rw [T.ordinary.real_agreement s h.1] at h
    exact h.2
  have germ (s : ℝ) (hs : s ∈ Ioo t (t + δ')) :
      f =ᶠ[𝓝 s] fun v => (G.wide.value (packetRealSourcePath T v) l : ℂ) := by
    obtain ⟨source', cut'⟩ := along s hs
    exact (branch_along G.same T cut' source').mono fun v hv => by simp only [f, hv]
  have analytic (s : ℝ) (hs : s ∈ Ioo t (t + δ')) : AnalyticAt ℝ f s := by
    obtain ⟨source', cut'⟩ := along s hs
    have path := realTestPath_analyticAt_backstep T ⟨0, T.path.smallestNode.pos⟩ rfl cut'
    have value := (G.branch.analytic _ source').comp path
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_pi_iff.mp value l)
  have transfer {c : ℝ} (c0 : 0 ≤ c) (pos : 0 < a) (bound : ∀ s ∈ Ioo t (t + δ'),
      ‖realJet a (fun s => (G.wide.value (packetRealSourcePath T s) l : ℂ)) s‖ ≤ c) : ‖realJet a f t‖ ≤ c := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have step (s : ℝ) : realJet (e + 1) f s = deriv (realJet e f) s := by
      simp only [realJet, Function.iterate_succ_apply']
    rw [step]
    refine norm_deriv_le_of_right δ'0 c0 (fun s hs => ?_) (fun s hs => ?_)
    · have h : AnalyticAt ℝ (realJet e f) s := by
        simp only [realJet]
        exact (analytic s hs).iterated_deriv e
      exact h.differentiableAt
    · rw [← step]
      have eq := (germ s hs).iteratedDeriv_eq (e + 1)
      simp only [iteratedDeriv_eq_iterate] at eq
      have h := bound s hs
      change ‖(fun g : ℝ → ℂ => deriv g)^[e + 1] f s‖ ≤ c
      rw [eq]
      exact h
  have within (s : ℝ) (hs : s ∈ Ioo t (t + δ')) : s ∈ Ioo t (t + δ) :=
    ⟨hs.1, hs.2.trans_le (by linarith [min_le_left δ (hi - t)])⟩
  constructor
  · rcases Nat.eq_zero_or_pos a with rfl | pos
    · refine le_max_of_le_right ?_
      have h := mem_closedBall_iff_norm.mp (G.actual.root_room G.branch source)
      have h₁ := norm_add_le (G.branch.value (packetRealSourcePath T t) - u) u
      rw [sub_add_cancel] at h₁
      have h₂ := norm_le_pi_norm (G.branch.value (packetRealSourcePath T t)) l
      change ‖((G.branch.value (packetRealSourcePath T t) l : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      linarith
    · exact (transfer D0.le pos fun s hs => (jets s (within s hs) a pos high l).1).trans (le_max_left _ _)
  · intro pos L window
    exact transfer ((small L).nonnegative t) pos fun s hs => (jets s (within s hs) a pos high l).2 L window

/-- The graph represents the contracted root of the old equations at every far target above the real ray: the second
clause of the comparison contract. Source: `04-calculus.tex:825–925`. -/
theorem Family.rootClause (fam : G.Family A) (fit : G.InBox Q V) {N broad M : ℕ} {ρ broadRadius C p : ℝ}
    (sheets : FamilySheets G.branch W.chart G.room G.wide G.centre G.old G.tag V A weight G.sidePower N broad M ρ broadRadius C p) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i sign (j : Fin m) z, z ∈ usablePacketBand (A.test i) sign j →
      0 < signedHeight sign z → ChartTarget S.context.freeDomain A far i z →
      ∃ rep : VectorRepresentativeAt (G.graph.atDepth sign j.castSucc)
          (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z),
        TubeRootAt G.branch (A.test i) sign j z
          (G.graph.erase (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j)) N broad broadRadius C
          ((G.graph.atDepth sign j.castSucc).value rep.representative) := by
  obtain ⟨far₁, common₁, points⟩ := fam.exists_points fit
  obtain ⟨far₂, common₂, root⟩ := sheets.root
  refine ⟨⟨far₁.comparisons ++ far₂.comparisons⟩, common₁.append common₂, fun i sign j z usable upward target => ?_⟩
  obtain ⟨ready₁, ready₂⟩ := (RateThreshold.ready_append far₁ far₂).mp target.1.2.2
  obtain ⟨_, _, sheet, recorded, tube⟩ := root i sign j z (points far₂ i sign j z usable upward ready₁ ready₂ target.2.1)
  obtain ⟨rep, value⟩ := recordedGraph_representative (unique := G.scheme.unique) (R := G.actual) (B := G.branch) (L := L)
    (products := G.products) (real := G.real) sheet recorded
  rw [← value] at tube
  exact ⟨rep, tube⟩

end SheetGraph

#print axioms SheetGraph.Family.exists_points
#print axioms SheetGraph.Family.exists_firstMark
#print axioms SheetGraph.Family.realClause
#print axioms SheetGraph.Family.rootClause

end Hilbert16.CleanRoom
