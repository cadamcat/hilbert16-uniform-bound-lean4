import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BlockLiteralFactors
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.EmbeddedQuietSelection
import Hilbert16.CleanRoom.Tools.EmbeddedQuietStore
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.QuietStoreFreeComparison
import Hilbert16.CleanRoom.Tools.RegularWidthCut
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedSeriesAtRightStore
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestCutReceipts
import Hilbert16.CleanRoom.Tools.RetestFormulaAfterQuietStore
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StoredCenterSection
import Hilbert16.CleanRoom.Tools.StoredSelectedComparison
import Hilbert16.CleanRoom.Transport
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A chart compared with itself, with its ordinary inputs stored

A chart is compared with itself: every operation of its history is paired
with itself, the anchors hit themselves, and every cut of its history admits
its own free room. Storing the ordinary inputs and then selecting anchors on
the new side keeps the comparison; the stores shift the clock by a fixed
tail, and the selection makes the anchors hit any prescribed later clock.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,247–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention

/-- The unchanged comparison raises every formula to itself. -/
theorem identity_raise_formula (X : Endpoint source) (f : PacketFormula (X.d+1) X.n X.m X.k) :
    (Retention.identity X).raise f = f := by
  unfold Retention.raise
  rw [show extendScaleCoefficient (Retention.identity X).node = id from funext extendScaleCoefficient_refl]
  exact PacketFormula.map_identity f

set_option backward.isDefEq.respectTransparency false in
/-- A chart is the same stage as itself on its own clock. -/
theorem identity_sameStage (X : Endpoint source) : (Retention.identity X).SameStage id := by
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp
    (X.field.core.ordinaryDomain_open.mem_nhds X.field.core.ordinary_contains)
  refine ⟨strictMono_id, Eventually.of_forall fun a => Retention.identity_project X _,
    Eventually.of_forall fun _ => rfl, ⟨r, hr, Eventually.of_forall fun a => ?_⟩, fun i => ?_⟩
  · have free := ((X.field.core.real_domain_product _).mp (X.anchors.admissible a)).2
    obtain ⟨ε, hε, room⟩ := Metric.mem_nhds_iff.mp (X.field.core.freeDomain_open.mem_nhds free)
    refine ⟨ε, hε, fun x dx dfree => ?_⟩
    have inside : x ∈ X.field.core.realDomain := by
      apply (X.field.core.real_domain_product _).mpr
      exact ⟨ball (mem_ball.mpr dx), room (mem_ball.mpr dfree)⟩
    rw [Retention.identity_project]
    exact ⟨inside, inside, rfl, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨fun sign γ => ?_, fun sign γ j hj => (hj ⟨j, rfl⟩).elim⟩
    show _ = ((Quotient.out (((X.slots i).core.tree.array sign).coeff (exponentOfCoordinates X.m γ) :
      Germ (𝓝 X.b) ℂ) : Space X.n → ℂ) : Germ (𝓝 X.b) ℂ)
    rw [show extendScaleCoefficient (Retention.identity X).node γ = γ from extendScaleCoefficient_refl γ]
    exact (Quotient.out_eq _).symm

private theorem move_cases {N L : ℕ} {a : Space N} {c : Space L} (M : Move a c) :
    (∃ (c' : Space N) (T : Space N ≃L[ℝ] Space N), M.instruction = .affine a c' T) ∨
    (∃ (q : ℕ) (r : Space q), M.instruction = .passive r) ∨
    (∃ (l : ℕ) (_ : N = l + 1), M.instruction = .restrict l) := by
  cases M with
  | affine b c T => exact Or.inl ⟨c, T, rfl⟩
  | passive b r u conv => exact Or.inr (Or.inl ⟨_, r, rfl⟩)
  | «section» => exact Or.inr (Or.inr ⟨_, rfl, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Every actual operation is paired with itself by the unchanged comparison. -/
theorem identity_step {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i) :
    (Retention.identity U).step i i := by
  cases h with
  | absorb U f adm ok pos can =>
    exact Or.inl ⟨f, rfl, by rw [identity_raise_formula]⟩
  | move U M ok points =>
    rcases move_cases M with ⟨c', L, hM⟩ | ⟨q, r, hM⟩ | ⟨l, hl, hM⟩
    · rw [hM]
      exact Or.inr (Or.inl ⟨c', L, c', L, rfl, rfl,
        ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun j hj => (hj ⟨j, rfl⟩).elim⟩⟩)
    · rw [hM]
      exact Or.inr (Or.inr (Or.inl ⟨q, r, rfl, rfl⟩))
    · rw [hM]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, l, hl, hl, rfl, rfl, rfl⟩)))
  | solve H idx reg ok s strict along =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, idx, rfl, rfl, rfl, rfl,
      fun _ => rfl⟩))))
  | adjust U offset small fixed ok =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
  | narrow E U W cut points =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨U, W, U, W, rfl, rfl,
      fun _ h => h, fun _ h => h⟩)))))
  | select U s grows =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))

private theorem pairedPaths_diag {α : Type*} {R : α → α → Prop} {Q : α → Prop} :
    ∀ (l : List α), (∀ c ∈ l, R c c) → PairedPaths R Q l l
  | [], _ => .nil
  | c :: l, h => .pair (h c (by simp)) (pairedPaths_diag l fun d hd => h d (by simp [hd]))

set_option backward.isDefEq.respectTransparency false in
/-- Every operation of a history is paired with itself, through the
unchanged comparison of the chart before it. -/
theorem identity_embeddedFreeSteps (X : Endpoint source) :
    (Retention.identity X).EmbeddedFreeSteps id := by
  apply pairedPaths_diag
  intro c hc
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem hc
  have read : X.instructions[j]? = some c.instruction := by
    simp [Endpoint.instructions, ← eq]
    exact ⟨_, List.getElem?_eq_getElem hj, rfl⟩
  have act := X.each_actual j _ read
  have before : X.atStep j = c.before := by
    simp [Endpoint.atStep, List.getElem?_eq_getElem hj, eq]
  rw [before] at act
  have prior : c.before.Earlier X := Endpoint.before_earlier hc
  refine ⟨Retention.identity c.before, id, identity_sameStage c.before,
    identity_sameInsertion_earlier prior, identity_step act, ?_, ?_,
    Eventually.of_forall fun _ => rfl, ?_⟩
  · intro i
    have le := prior.d_le
    exact ⟨⟨i.val, by omega⟩, rfl, rfl⟩
  · cases hi : c.instruction with
    | @absorb d N M K f =>
      have arity := X.store_arity_at hc hi
      have le := X.store_arity_le hc hi
      exact ⟨⟨c.before.d + 1, by omega⟩, rfl, rfl⟩
    | _ => trivial
  · intro W
    refine Eventually.of_forall fun _ _ => Eventually.of_forall fun x => ?_
    rw [Retention.identity_project, Retention.identity_project]

/-- After a cut, the free room of the new chart is the cut room. -/
private theorem narrow_free_eq {V₀ V₁ : Endpoint source} {i : Instruction} (step : ActualStep V₀ V₁ i)
    {N K : ℕ} {U : Set (Space N)} {W : Set (Space K)} (eq : i = .narrow U W) :
    ∃ hk : V₁.k = K, ∀ v ∈ V₁.field.core.freeDomain, (fun j => v (Fin.cast hk.symm j)) ∈ W := by
  cases step with
  | narrow E U' W' cut points =>
    cases eq
    exact ⟨rfl, fun v hv => hv⟩
  | move _ M ok points =>
    rcases V₀ with ⟨Tag, M₀, K₀, N₀, d, G, c, Y, B, H⟩
    cases M <;> simp [Move.instruction] at eq
  | absorb | solve | adjust | select => cases eq

set_option backward.isDefEq.respectTransparency false in
/-- Every cut of a history admits the free room of its end. -/
theorem identity_cuts (X : Endpoint source) :
    X.history.chain.cutsAdmit
      (fun x : Space X.k => x ∘ (Retention.identity X).free ∈ X.field.core.freeDomain) := by
  rw [StageChain.cutsAdmit_iff_positions]
  intro q hq dim U W hnarrow x _ hold
  have hq' : q ∈ X.path := hq
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem hq'
  have read : X.instructions[j]? = some q.instruction := by
    simp [Endpoint.instructions, ← eq]
    exact ⟨_, List.getElem?_eq_getElem hj, rfl⟩
  have act := X.each_actual j _ read
  obtain ⟨hk, room⟩ := narrow_free_eq act hnarrow
  have next : (X.atStep (j+1)).Earlier X := X.atStep_earlier (j+1)
  have sameK : (X.atStep (j+1)).k = X.k := hk.trans dim
  have inNext := next.free_subset_cast sameK (x := fun l => x (Fin.cast dim.symm l)) hold
  have inW := room _ inNext
  have back : (fun l : Fin q.before.k =>
      x (Fin.cast dim.symm (Fin.cast sameK (Fin.cast hk.symm l)))) = x := by
    funext l
    rw [Fin.cast_cast, Fin.cast_cast, Fin.cast_eq_self]
  rw [← back]
  exact inW

/-- A chart is a named replay of itself on its own clock. -/
theorem identity_namedReplayData (X : Endpoint source) :
    (Retention.identity X).NamedReplayData X id id :=
  ⟨identity_passive X, identity_sameStage X, identity_matchesAlongFree X,
    fun _ _ _ => (reindexSeries_identity _).symm, identity_embeddedFreeSteps X,
    fun a => Retention.identity_project X _, fun _ => ⟨rfl, fun i _ _ h => (h ⟨i, rfl⟩).elim,
      fun i _ _ h => (h ⟨i, rfl⟩).elim⟩, identity_cuts X⟩

/-- A named replay stays one after a store on its new side, on the clock of
the store. -/
theorem NamedReplayData.storeRight {E D J : Endpoint source} {p : Retention E D} {sub track : ℕ → ℕ}
    (data : p.NamedReplayData J sub track) (f : PacketFormula (D.d+1) D.n D.m D.k)
    (adm : Stage.wellFormed D.slots D.anchors f) (ok : (D.history.packet f).isSome)
    (pos : ((D.history.packet f).get ok).Positive) (can : Stage.canStore D.slots D.anchors f ok) :
    (p.storeRight f adm ok pos can).NamedReplayData J (sub ∘ storeClock f ok can)
      (track ∘ storeClock f ok can) :=
  ⟨data.passive, p.storeRight_sameStage f adm ok pos can data.stage,
    data.room.storeRight f adm ok pos can, storeRight_backgroundSeries adm ok pos can data.background,
    data.steps.storeRight f adm ok pos can, fun a => data.hits (storeClock f ok can a),
    fun a => data.added (storeClock f ok can a), data.cuts⟩

/-- A named replay stays one after a selection of its new anchors. -/
theorem NamedReplayData.selectRight {E D J : Endpoint source} {p : Retention E D} {sub track : ℕ → ℕ}
    (data : p.NamedReplayData J sub track) {t : ℕ → ℕ} (ht : StrictMono t) :
    (p.selectRight ht).NamedReplayData J (sub ∘ t) (track ∘ t) := by
  obtain ⟨pass, ⟨mono, hits, time, ⟨r, hr, room⟩, arrays⟩, free, bg, steps, hit, added, cuts⟩ := data
  exact ⟨pass, ⟨mono.comp ht, ht.tendsto_atTop.eventually hits, ht.tendsto_atTop.eventually time,
    ⟨r, hr, ht.tendsto_atTop.eventually room⟩, arrays⟩, free.selectRight ht, bg, steps.selectRight ht,
    fun a => hit (t a), fun a => added (t a), cuts⟩

end Retention

#print axioms Retention.identity_raise_formula
#print axioms Retention.identity_sameStage
#print axioms Retention.identity_step
#print axioms Retention.identity_embeddedFreeSteps
#print axioms Retention.identity_cuts
#print axioms Retention.identity_namedReplayData
#print axioms Retention.NamedReplayData.storeRight
#print axioms Retention.NamedReplayData.selectRight

end Hilbert16.CleanRoom
