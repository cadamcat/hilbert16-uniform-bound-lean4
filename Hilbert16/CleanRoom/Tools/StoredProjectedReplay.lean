import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.PlanRealization
import Hilbert16.CleanRoom.Tools.ProjectedSelected
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedRegularBlock
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedDirection
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.TraceSlots
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.PackageProofs.OrdinaryPromotion.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The projected center replayed on a stored chart

A projected center of a chart is replayed on a later chart which is a named
replay of it, in two stages: first the normalization of the axis, then the
center block, the zero section and the final selections. The first stage
keeps the arrays of the normalized slot, so the replayed axis is normalized
along the retained direction; the replayed center block is the center block
of the replayed axis, and the zero section is replayed, after selections, by
the same zero section. The replayed chain is a selected projected center of
the later chart, whose derivative values and selected center scalar agree,
far out, with those of the original on the clock of the replay.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,256–269,691–748,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A list without corrections has every correction after a selection. -/
theorem selectsBeforeCorrections_of_none {is : List Instruction} (h : ∀ x ∈ is, x ≠ .adjust) :
    Instruction.SelectsBeforeCorrections is := by
  intro j hj
  exact absurd rfl (h _ (List.mem_of_getElem? hj))

/-- A projected center ends after the chart it starts from. -/
theorem projected.earlier {X Z : Endpoint source} {i : Fin (X.d+1)} {r : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
    {s : ℕ → ℕ} {w : ℕ → ℝ} (h : projected X i r Z j l s w) : X.Earlier Z := by
  obtain ⟨_,_,_,_,_,_,reached⟩ := h
  apply Reached.elim reached
  intro Y hY
  apply Reached.elim hY
  intro W hW
  apply Reached.elim hW
  rintro J ⟨_,_,_,_,_,start,step,pick,axisH,_⟩
  exact axisH.1.trans (start.trans (step.trans pick))

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A projected center replayed on a named replay of its chart is a selected
projected center of the replaying chart, on the replayed division; far out,
its derivative values and its selected center scalar are those of the
original on the clock of the replay, and the clock reads the original
reference indices. -/
theorem projected.replay_on_stored (calculus : Packages.FormulaPacketClosure source)
    (arrays : PureSelectedGraphArrays source) {X Z X₂ : Endpoint source} {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (past : X.Earlier Z) (hX₂ : X.Earlier X₂) (p₀ : Retention X X₂)
    {v : ℕ → ℕ} (hv : StrictMono v) (idx : X.indexAt X₂ hX₂ = X.indexAt Z past ∘ v)
    (data : p₀.NamedReplayData X (X.indexAt Z past ∘ v) (X.indexAt Z past ∘ v))
    (hn : X₂.n = X.n) (pslot : ∀ i, (p₀.slot i).val = i.val) :
    Reached source fun Z₂ => ∃ (j₂ : Fin (Z₂.d+1)) (s₂ : ℕ → ℕ) (w₂ : ℕ → ℝ) (τ : ℕ → ℕ) (M : ℕ),
      projectedSel X₂ (p₀.slot i) p Z₂ j₂ l s₂ w₂ ∧ StrictMono τ ∧
      (∀ a, X.indexAt X₂ hX₂ (s₂ a) = s (τ a)) ∧
      (∀ q, M ≤ q → w₂ q = w (τ q)) ∧ (∀ q, M ≤ q → Z₂.samples j₂ q = Z.samples j (τ q)) := by
  obtain ⟨_,_,clock,_,_,small,reached⟩ := h
  apply Reached.elim reached
  intro Y hY
  apply Reached.elim hY
  intro W hW
  apply Reached.elim hW
  rintro J ⟨z,j₀,a,b,u,start,step,pick,axisH,_,_,dimY,hj₀,hj,Winstr,Jinstr,⟨tail,Zinstr,allTail⟩,read⟩
  let pY : X.Earlier Y := axisH.1
  let pYZ : Y.Earlier Z := start.trans (step.trans pick)
  have splitIdx : X.indexAt Z past = X.indexAt Y pY ∘ Y.indexAt Z pYZ := Endpoint.indexAt_trans pY pYZ
  have nY : Y.n = X.n := axisH.2.1
  have lastz : z.val + 1 = Y.n := axisH.2.2.2.1
  obtain ⟨nz,c,L,axisInstr⟩ := axisH.2.2.2.2
  -- the first stage: the normalization of the axis
  have lenX : X.instructions.length = X.path.length := by simp [Endpoint.instructions]
  have dropY : Y.instructions.drop X.path.length = [.absorb (X.division i nz), .affine X.b c L] := by
    rw [axisInstr, ← lenX, List.drop_left]
  have hv₁ : StrictMono (Y.indexAt Z pYZ ∘ v) := (Endpoint.indexAt_strictMono pYZ).comp hv
  have data₁ : p₀.NamedReplayData X (X.indexAt Y pY ∘ (Y.indexAt Z pYZ ∘ v)) (X.indexAt Z past ∘ v) := by
    have e : X.indexAt Y pY ∘ (Y.indexAt Z pYZ ∘ v) = X.indexAt Z past ∘ v := by
      rw [splitIdx]
      rfl
    rw [e]
    exact data
  have paired₁ : Instruction.SelectsBeforeCorrections (Y.instructions.drop X.path.length) := by
    rw [dropY]
    apply selectsBeforeCorrections_of_none
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> intro e <;> cases e
  apply Reached.elim (pY.replay_paired_suffix p₀ calculus arrays hv₁ X₂.firstSlice paired₁ data₁)
  rintro Y₂ ⟨out₁,w₁,_,dataY,⟨g₁,time₁⟩,_,_,js₁,trace₁⟩
  rw [dropY] at trace₁
  have hw₁ : StrictMono w₁ := time₁ ▸ Endpoint.indexAt_strictMono g₁
  obtain ⟨⟨f',c',L',hjs₁⟩,pass₁,_,dY,dY₂,slot₁,nY₂⟩ := trace₁.axis_block (X.division i nz) X.b c L
  obtain ⟨E₁,D₁,q₁,j₁,js₁',hjs₁',_,_,rec₀,_⟩ := trace₁.cons_inv (fun _ h => by cases h)
  have hj₁ : j₁ = .absorb (p₀.raise (X.division i nz)) := by
    obtain ⟨_,_,_,_,hj⟩ := Retention.step_absorb_map rec₀.1
    exact hj
  obtain ⟨nz₂,_,divEq,_⟩ := data.stage.leading i nz
  have hj₁f : j₁ = .absorb f' := by
    have e := hjs₁'.symm.trans hjs₁
    exact (List.cons.inj e).1
  have hf : Instruction.absorb f' = .absorb (X₂.division (p₀.slot i) nz₂) := by
    rw [← hj₁f, hj₁, divEq]
  have Y₂instr : Y₂.instructions =
      X₂.instructions ++ [.absorb (X₂.division (p₀.slot i) nz₂), .affine X₂.b c' L'] := by
    rw [trace₁.instructions.1, hjs₁, hf]
  have nYY : Y₂.n = Y.n := by omega
  have lastSlot : (out₁.slot (Fin.last Y.d)).val = Y₂.d := by
    rw [slot₁ _ (by simp [dY]), dY₂]
  have dirY₂ : Y₂.NormalizedDirection i.val (out₁.ordinary z) p :=
    out₁.normalizedDirection_of_arrays axisH.2.2.1 (dataY.stage.2.2.2.2 _) lastSlot
      (X₂.reached _ ⟨g₁, dY₂, p₀.slot i, nz₂, c', L', pslot i, Y₂instr⟩)
  -- the second stage: the center block, the zero section and the selections
  have lenY : Y.instructions.length = Y.path.length := by simp [Endpoint.instructions]
  have dropZ : Z.instructions.drop Y.path.length =
      ([.absorb ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
          (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) ++
      (.restrict a :: tail) := by
    rw [Zinstr, Jinstr, Winstr, ← lenY]
    simp only [List.append_assoc, List.drop_left, List.singleton_append, List.cons_append, List.nil_append]
  have hv₂ : StrictMono (v ∘ w₁) := hv.comp hw₁
  have dataZ : out₁.NamedReplayData X (Y.indexAt Z pYZ ∘ (v ∘ w₁)) ((X.indexAt Z past ∘ v) ∘ w₁) := dataY
  have paired₂ : Instruction.SelectsBeforeCorrections (Z.instructions.drop Y.path.length) := by
    rw [dropZ]
    apply selectsBeforeCorrections_of_none
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rw [List.mem_singleton] at hx
        subst hx
        intro e
        cases e
      · intro e
        subst e
        simp [Replacement.regular, Replacement.withFresh] at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · intro e
        cases e
      · rw [allTail x hx]
        intro e
        cases e
  apply Reached.elim (pYZ.replay_paired_suffix out₁ calculus arrays hv₂ Y₂.firstSlice paired₂ dataZ)
  rintro Z₂ ⟨out₂,w₂,_,dataZ₂,⟨g₂,time₂⟩,_,_,js₂,trace₂⟩
  rw [dropZ] at trace₂
  have hw₂ : StrictMono w₂ := time₂ ▸ Endpoint.indexAt_strictMono g₂
  -- the slot of the center scalar
  have slotJ : (out₂.slot j).val = Y₂.d + 1 := by
    rw [trace₂.slot_new j (by omega)]
    omega
  obtain ⟨E₃,D₃,q₃,jsC,jsR,_,trC,trR⟩ := trace₂.split ([.absorb ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
          (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
  have slotLast : ∀ x : Fin (Y.d+1), x.val = Y.d → (out₁.slot x).val = Y₂.d := by
    intro x hx
    rw [slot₁ x (by omega), dY₂]
  obtain ⟨a',hV,z',hz',b',hC⟩ := trC.regular_center_block pass₁ b u dimY lastz slotLast
  have ha : a = a' := by omega
  subst ha
  obtain ⟨pass₃,size₃⟩ := trC.passive_size pass₁
  have le₃ : E₃.n ≤ D₃.n := by simpa using Fintype.card_le_of_embedding q₃.ordinary
  have eq₃ : D₃.n = E₃.n := by omega
  obtain ⟨pre,rest,Dm,DJ,_,allPre,allRest,hDm,hDJ,hZ₂,iDm,iDJ,iZ₂⟩ := trR.restrict_head pass₃ eq₃ allTail
  have zEq : out₁.ordinary z = z' := Fin.ext (by rw [pass₁.1 z]; omega)
  have axisY₂ : axis X₂ (p₀.slot i) p Y₂ z' := by
    refine ⟨g₁, nY₂, ?_, hz', nz₂, c', L', Y₂instr⟩
    rw [pslot i, ← zEq]
    exact dirY₂
  have W₂instr : D₃.instructions = Y₂.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y₂.d) :
        PacketFormula (Y₂.d+1) Y₂.n Y₂.m Y₂.k).centerSum z' p l (p-1))] ++
      Replacement.regular b' u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (PacketFormula.base (Fin.last Y₂.d).castSucc : PacketFormula (Y₂.d+2) (a+1) Y₂.m Y₂.k)) := by
    rw [trC.instructions.1, hC, List.append_assoc]
  have dimJ₂ : DJ.n = a := (Dm.restrict_inputAt hDJ iDJ).2.1
  let start₂ : Y₂.Earlier D₃ := trC.earlier.2
  let chain₂ : Y₂.Earlier Z₂ := (start₂.trans (hDm.trans hDJ)).trans hZ₂
  have chainIdx : Y₂.indexAt Z₂ chain₂ = w₂ := time₂
  -- the derivative values of the replayed axis
  have raiseG : out₁.raise ((PacketFormula.deriv z)^[p-1]
        (PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k)) =
      (PacketFormula.deriv z')^[p-1] (PacketFormula.base (Fin.last Y₂.d)) := by
    unfold Retention.raise
    rw [PacketFormula.map_iterate_deriv_any, zEq]
    congr 1
    change PacketFormula.base (out₁.slot (Fin.last Y.d)) = _
    rw [show out₁.slot (Fin.last Y.d) = Fin.last Y₂.d from Fin.ext lastSlot]
  have valuesW : ∀ᶠ q in atTop, derivativeValues Y₂ z' p q =
      derivativeValues Y z p (Y.indexAt Z pYZ (v (w₁ q))) := by
    filter_upwards [dataY.stage.values ((PacketFormula.deriv z)^[p-1]
      (PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k))] with q hq
    have e := hq.self_of_nhds
    rw [dataY.hits q, raiseG] at e
    exact e
  have valuesS : ∀ᶠ q in atTop, Z₂.samples (out₂.slot j) q = Z.samples j (((v ∘ w₁) ∘ w₂) q) := by
    filter_upwards [dataZ₂.stage.germs] with q hq
    have e := (hq.self_of_nhds).2 j
    rw [dataZ₂.hits q] at e
    exact e
  have readZ (q : ℕ) : w q = derivativeValues Y z p (Y.indexAt Z pYZ q) := by
    rw [read q]
    congr 1
    rw [Endpoint.indexAt_trans start (step.trans pick), Endpoint.indexAt_trans step pick]
    rfl
  let τ : ℕ → ℕ := (v ∘ w₁) ∘ w₂
  have hτ : StrictMono τ := hv₂.comp hw₂
  let w₂' : ℕ → ℝ := fun q => derivativeValues Y₂ z' p (Y₂.indexAt Z₂ chain₂ q)
  have both : ∀ᶠ q in atTop, w₂' q = w (τ q) ∧ Z₂.samples (out₂.slot j) q = Z.samples j (τ q) := by
    filter_upwards [hw₂.tendsto_atTop.eventually valuesW, valuesS] with q hq hs
    refine ⟨?_, hs⟩
    change derivativeValues Y₂ z' p (Y₂.indexAt Z₂ chain₂ q) = w (τ q)
    rw [chainIdx, readZ]
    exact hq
  obtain ⟨M, hM⟩ := eventually_atTop.mp both
  have sEq (q : ℕ) : s q = X.indexAt Z past q := by
    apply X.history.strict.injective
    change X.index (s q) = X.index (X.indexAt Z past q)
    rw [← clock q]
    exact congrFun past.index_eq q
  have s₂Eq : X₂.indexAt Z₂ (g₁.trans g₂) = w₁ ∘ w₂ := by
    rw [Endpoint.indexAt_trans g₁ g₂, time₁, time₂]
  refine Z₂.reached _ ⟨out₂.slot j, X₂.indexAt Z₂ (g₁.trans g₂), w₂', τ, M,
    ⟨(Endpoint.indexAt_strictMono _), fun q => congrFun (g₁.trans g₂).index_eq q, ?_,
      Y₂, D₃, Dm, DJ, z', a, b', u, start₂, hDm, hDJ, hZ₂, axisY₂, dimJ₂, hV, slotJ, W₂instr,
      ⟨pre, iDm, allPre⟩, iDJ, ⟨rest, iZ₂, allRest⟩, fun q => rfl⟩, hτ, ?_,
    fun q hq => (hM q hq).1, fun q hq => (hM q hq).2⟩
  · have lim : Tendsto (w ∘ τ) atTop (𝓝 0) := small.comp hτ.tendsto_atTop
    refine lim.congr' ?_
    filter_upwards [eventually_ge_atTop M] with q hq
    exact (hM q hq).1.symm
  · intro q
    rw [idx, s₂Eq, sEq]
    rfl

#print axioms selectsBeforeCorrections_of_none
#print axioms projected.earlier
#print axioms projected.replay_on_stored

end Hilbert16.CleanRoom.InductionCases
