import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PaddedThicknessList
import Hilbert16.CleanRoom.Tools.PaddedTrace
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.PairedCorrections
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedAdmission
import Hilbert16.CleanRoom.Tools.ReplayedBlockWidth
import Hilbert16.CleanRoom.Tools.ReplayedOrdinaryStores
import Hilbert16.CleanRoom.Tools.ReplayedThicknessWidth
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.StoredCenterSection
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.Retest.PrefixSupport
/-! # The thickness list read through a replay with quiet selections

Along a replay with quiet selections every comparison has the same insertion,
so every stage of the replaying chart has the added ordinary inputs and its
interchange fixes them; with corrections which keep the added inputs, the
added inputs pass from the start of the replay to its end. A replay with quiet
selections of the thickness list after stores of the ordinary inputs stores
the shifted inputs in front, and is a thickness list with runs of selections:
its operations keep the room or correct, its corrections follow selections,
and every regular width of an admitted chart is read exactly on the chart
which replays it. A change replayed by a lifted change is replayable when the
old one is.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,302–318,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-! ## The added inputs along a replay with quiet selections -/

/-- Every stage of the replaying chart along a replay with quiet selections has
the added ordinary inputs, and its interchange fixes them. -/
theorem Retention.PaddedTrace.added_at {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {is js : List Instruction} (h : p.PaddedTrace r is js) :
    ∀ c, D.path.length ≤ c → c ≤ D'.path.length →
      D.n - E.n ≤ (D'.atStep c).n ∧ ∀ i, D'.instructions[c]? = some i →
        ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), i = .affine b' c' L' →
          ∀ j' : Fin N, j'.val < D.n - E.n → b' j' = c' j' ∧ ∀ x, L' x j' = x j' := by
  induction h with
  | @nil E D p =>
    intro c h₁ h₂
    obtain rfl : c = D.path.length := by omega
    refine ⟨by rw [Endpoint.atStep_length]; omega, fun i hi => ?_⟩
    rw [List.getElem?_eq_none (by simp [Endpoint.instructions])] at hi
    cases hi
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    intro c h₁ h₂
    have actD := record.2.1
    have lenD₁ : D₁.path.length = D.path.length + 1 := by
      have := congrArg List.length actD.instructions
      simpa [Endpoint.instructions] using this
    have size : D₁.n - E₁.n = D.n - E.n := by
      have := record.2.2.1.2.2.2
      omega
    rcases Nat.lt_or_ge c (D.path.length + 1) with lt | ge
    · obtain rfl : c = D.path.length := by omega
      have early : D.Earlier D' := actD.earlier.trans rest.earlier.2
      have instrs : D'.instructions = D.instructions ++ j :: js := by
        rw [rest.instructions.1, actD.instructions]
        simp
      refine ⟨by rw [early.atStep_length]; omega, fun i' hi' => ?_⟩
      rw [instrs, List.getElem?_append_right (by simp [Endpoint.instructions])] at hi'
      simp [Endpoint.instructions] at hi'
      subst hi'
      exact Retention.step_fixes record.1 passive
    · obtain ⟨s₁, s₂⟩ := ih c (by omega) h₂
      rw [size] at s₁ s₂
      exact ⟨s₁, s₂⟩
  | @quiet E D D₁ E' D' p q r is js actual passive same passive' slots maps opens rest ih =>
    intro c h₁ h₂
    have lenD₁ : D₁.path.length = D.path.length + 1 := by
      have := congrArg List.length actual.instructions
      simpa [Endpoint.instructions] using this
    have size : D₁.n - E.n = D.n - E.n := by
      have := same.2.2.2
      omega
    rcases Nat.lt_or_ge c (D.path.length + 1) with lt | ge
    · obtain rfl : c = D.path.length := by omega
      have early : D.Earlier D' := actual.earlier.trans rest.earlier.2
      have instrs : D'.instructions = D.instructions ++ .select :: js := by
        rw [rest.instructions.1, actual.instructions]
        simp
      refine ⟨by rw [early.atStep_length]; omega, fun i' hi' => ?_⟩
      rw [instrs, List.getElem?_append_right (by simp [Endpoint.instructions])] at hi'
      simp [Endpoint.instructions] at hi'
      subst hi'
      intro N b' c' L' bad
      cases bad
    · obtain ⟨s₁, s₂⟩ := ih c (by omega) h₂
      rw [size] at s₁ s₂
      exact ⟨s₁, s₂⟩

/-- Along a replay with quiet selections whose corrections keep the added
inputs, the added inputs pass from the start of the replaying chart to its
end. -/
theorem Retention.PaddedTrace.passesAdded {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {is js : List Instruction} (h : p.PaddedTrace r is js) {fresh : Set ℕ}
    (corrected : ∀ c, D'.instructions[c]? = some .adjust → ∀ a,
      (D'.atStep c).KeepsInputsAt (D'.atStep (c+1)) (D.n - E.n) fresh a) :
    D.PassesAdded D' h.earlier.2 (D.n - E.n) fresh := by
  have hD : D.Earlier D' := h.earlier.2
  have len : D'.path.length = D.path.length + js.length := by
    have := congrArg List.length h.instructions.1
    simpa [Endpoint.instructions] using this
  have full := D'.passesAdded_steps (p := D.path.length) (e := D.n - E.n) (fresh := fresh)
    (D'.path.length - D.path.length) (by omega)
    (fun c h₁ h₂ => (h.added_at c h₁ (by omega)).1)
    (fun c i h₁ h₂ read => (h.added_at c h₁ (by omega)).2 i read)
    (fun c _ _ read a => corrected c read a)
  exact full.congr hD.atStep_length (by rw [Nat.add_sub_cancel' (by omega), D'.atStep_length]) _

#print axioms Retention.PaddedTrace.added_at
#print axioms Retention.PaddedTrace.passesAdded

/-! ## The thickness list with runs of selections -/

/-- The thickness list with runs of selections is its stores followed by the
list without stores. -/
theorem thicknessListR_stores_split (S : List Instruction) {d₀ N₀ M₀ K₀ N₁ : ℕ}
    (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁)
    (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n) (b : Space a) (u : Space 1) (k₁ k₂ k₃ : ℕ) :
    thicknessListR S f b₀ c₀ L₀ Y e l a z b u k₁ k₂ k₃ =
      S ++ thicknessListR [] f b₀ c₀ L₀ Y e l a z b u k₁ k₂ k₃ := by
  simp only [thicknessListR, List.nil_append, List.append_assoc]

/-- An operation of the thickness list with runs of selections is an
operation of the thickness list or a selection. -/
theorem thicknessListR_mem (S : List Instruction) {d₀ N₀ M₀ K₀ N₁ : ℕ}
    (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁)
    (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n) (b : Space a) (u : Space 1) (k₁ k₂ k₃ : ℕ)
    {i : Instruction} (hi : i ∈ thicknessListR S f b₀ c₀ L₀ Y e l a z b u k₁ k₂ k₃) :
    i ∈ thicknessList S f b₀ c₀ L₀ Y e l a z b u ∨ i = .select := by
  simp only [thicknessListR, thicknessList, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hi ⊢
  tauto

/-- Every operation of the thickness list with runs of selections keeps the
room or is the correction. -/
theorem thicknessListR_keepsRoom (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1) (k₁ k₂ k₃ : ℕ) :
    ∀ i ∈ thicknessListR S f b₀ c₀ L₀ Y e l a z b u k₁ k₂ k₃, i.KeepsRoom ∨ i = .adjust := by
  intro i hi
  rcases thicknessListR_mem S f b₀ c₀ L₀ Y e l a z b u k₁ k₂ k₃ hi with h | h
  · exact thicknessList_keepsRoom S absorbs f b₀ c₀ L₀ Y e l a z b u i h
  · subst h
    exact Or.inl trivial

/-- The thickness list with runs of selections has its correction. -/
theorem adjust_mem_thicknessListR (S : List Instruction) {d₀ N₀ M₀ K₀ N₁ : ℕ}
    (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁)
    (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n) (b : Space a) (u : Space 1) (k₁ k₂ k₃ : ℕ) :
    Instruction.adjust ∈ thicknessListR S f b₀ c₀ L₀ Y e l a z b u k₁ k₂ k₃ := by
  simp [thicknessListR]

/-- The thickness list with runs of selections has its first store. -/
theorem absorb_mem_thicknessListR (S : List Instruction) {d₀ N₀ M₀ K₀ N₁ : ℕ}
    (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁)
    (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n) (b : Space a) (u : Space 1) (k₁ k₂ k₃ : ℕ) :
    Instruction.absorb f ∈ thicknessListR S f b₀ c₀ L₀ Y e l a z b u k₁ k₂ k₃ := by
  simp [thicknessListR]

/-- The correction of the thickness list with runs of selections follows a
selection. -/
theorem thicknessListR_selects (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1) (k₁ k₂ k₃ : ℕ) :
    Instruction.SelectsBeforeCorrections (thicknessListR S f b₀ c₀ L₀ Y e l a z b u k₁ k₂ k₃) := by
  have pair : Instruction.SelectsBeforeCorrections [.select, .adjust] := by
    intro j hj
    rcases j with _ | _ | j
    · simp at hj
    · exact ⟨0, rfl, rfl⟩
    · simp at hj
  have shape : ∃ A B : List Instruction, (∀ q ∈ A, q ≠ .adjust) ∧ (∀ q ∈ B, q ≠ .adjust) ∧
      thicknessListR S f b₀ c₀ L₀ Y e l a z b u k₁ k₂ k₃ = A ++ [.select, .adjust] ++ B := by
    refine ⟨S ++ List.replicate (k₁+1) .select ++ [.absorb f,.affine b₀ c₀ L₀] ++
      ([.absorb ((PacketFormula.base (Fin.last Y.d) :
        PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) ++
      List.replicate (k₂+1) .select, List.replicate k₃ .select, ?_, ?_, ?_⟩
    · intro q hq hqa
      subst hqa
      simp [List.mem_append, List.mem_replicate, Replacement.regular, Replacement.withFresh] at hq
      obtain ⟨_, _, _, _, _, h⟩ := absorbs _ hq
      cases h
    · intro q hq hqa
      rw [(List.mem_replicate.mp hq).2] at hqa
      cases hqa
    · rw [thicknessListR, show k₂ + 2 = (k₂ + 1) + 1 from rfl, List.replicate_succ' (n := k₂ + 1)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨A', B', hA, hB, eq⟩ := shape
  rw [eq]
  exact ((Instruction.SelectsBeforeCorrections.of_no_adjust hA).append pair).append
    (Instruction.SelectsBeforeCorrections.of_no_adjust hB)

/-- A passive replay with quiet selections of stores of shifted ordinary
inputs followed by any list stores the inputs shifted by the passive block in
front. -/
theorem Retention.PaddedTrace.front_stores {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} (pass : p.Passive) (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f) {o : ℕ}
    (stores : ∀ t < S.length, ∃ i, S[t]? = some i ∧ i.StoresInput (o + t))
    {rest js : List Instruction} (trace : p.PaddedTrace r (S ++ rest) js) :
    ∀ t < S.length, ∃ j, js[t]? = some j ∧ j.StoresInput ((D.n - E.n) + o + t) := by
  have closedS : ∀ i ∈ S, i ≠ .select ∧ i ≠ .adjust ∧ ∀ l, i ≠ .restrict l := by
    intro i hi
    obtain ⟨_,_,_,_,_,rfl⟩ := absorbs i hi
    exact ⟨fun h => (by cases h),fun h => (by cases h),fun _ h => (by cases h)⟩
  obtain ⟨E₁,D₁,q,js₁,js₂,rfl,trS,_⟩ := trace.split_closed S closedS
  have noRestrict : ∀ s l : ℕ, S[s]? ≠ some (Instruction.restrict l) := by
    intro s l h
    exact (closedS _ (List.mem_of_getElem? h)).2.2 l rfl
  have front := trS.front_stores pass noRestrict stores
  intro t ht
  obtain ⟨j,hj,st⟩ := front t ht
  refine ⟨j,?_,st⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
  exact hj

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The block of a retested start between its stage at the original chart and
its stage at the chart of the thickness list, when the block is the list
itself or a passive replay of it with quiet selections, is a thickness list
with runs of selections after stores of the shifted ordinary inputs. -/
theorem Segment.block_thickness_listR {X W W' : Endpoint source} (Q : Segment X W W')
    {cs : List (Change X.m X.k)}
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁)
    {Y : Endpoint source} {e l a : ℕ} {z : Fin Y.n} (b : Space a) (u : Space 1)
    (dimY : Y.n = a+1) (lastz : z.val+1 = Y.n) (dY : Y.d = X.d + X.n + 1)
    (list : cs.flatMap Change.instructions = thicknessList X.ordinaryStores f b₀ c₀ L₀ Y e l a z b u)
    (traceW : (W = X ∧ Q.changes.flatMap Change.instructions = cs.flatMap Change.instructions) ∨
      ∃ (E₀ E₁ D₁ : Endpoint source) (q₁ : Retention E₀ W) (q₂ : Retention E₁ D₁), E₀ = X ∧ q₁.Passive ∧
        q₁.PaddedTrace q₂ (cs.flatMap Change.instructions) (Q.changes.flatMap Change.instructions)) :
    ∃ (S : List Instruction) (d₁ N₂ M₁ K₁ N₃ : ℕ) (f' : PacketFormula d₁ N₂ M₁ K₁) (b₁ c₁ : Space N₃)
      (L₁ : Space N₃ ≃L[ℝ] Space N₃) (V : Endpoint source) (a' : ℕ) (z' : Fin V.n) (b' : Space a')
      (k₁ k₂ k₃ : ℕ),
      V.n = a'+1 ∧ z'.val+1 = V.n ∧ V.d = W.d + S.length + 1 ∧ S.length = X.n ∧
      (∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f) ∧
      (∀ t < S.length, ∃ i, S[t]? = some i ∧ i.StoresInput ((W.n - X.n) + 0 + t)) ∧
      Q.changes.flatMap Change.instructions = thicknessListR S f' b₁ c₁ L₁ V e l a' z' b' u k₁ k₂ k₃ := by
  have lenS : X.ordinaryStores.length = X.n := by simp [Endpoint.ordinaryStores]
  rcases traceW with ⟨hW,eq⟩ | ⟨E₀,E₁,D₁,q₁,q₂,hE,pass,traceW⟩
  · subst W
    refine ⟨X.ordinaryStores,_,_,_,_,_,f,b₀,c₀,L₀,Y,a,z,b,0,0,0,dimY,lastz,by rw [dY,lenS],lenS,
      X.ordinaryStores_absorbs,fun t ht => ?_,by rw [eq, list, thicknessListR_zero]⟩
    simpa using X.ordinaryStores_stores t ht
  subst E₀
  rw [list, ← thicknessListR_zero] at traceW
  obtain ⟨X₂,V,W₂,S',f',c',L',a',z',b',k₁,k₂,k₃,hV,hz,hVd,_,_,hlen,habs,hjs,_⟩ :=
    traceW.stored_thickness_listR pass X.ordinaryStores X.ordinaryStores_absorbs f b₀ c₀ L₀ b u dimY lastz
      (by rw [dY,lenS])
  have traceS := traceW
  rw [thicknessListR_stores_split] at traceS
  have front := traceS.front_stores pass X.ordinaryStores X.ordinaryStores_absorbs X.ordinaryStores_stores
  have stores : ∀ t < S'.length, ∃ i, S'[t]? = some i ∧ i.StoresInput ((W.n - X.n) + 0 + t) := by
    intro t ht
    obtain ⟨j,hj,st⟩ := front t (by omega)
    refine ⟨j,?_,st⟩
    rw [hjs, thicknessListR_stores_split, List.getElem?_append_left ht] at hj
    exact hj
  exact ⟨S',_,_,_,_,_,f',X₂.b,c',L',V,a',z',b',k₁,k₂,k₃,hV,hz,by rw [hVd,hlen],hlen.trans lenS,habs,
    stores,hjs⟩

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every regular width with a moderate unit of an admitted chart is read
exactly on the chart which replays the block of the thickness list with runs
of selections. -/
theorem Segment.replayed_block_widthR (calculus : Packages.FormulaPacketClosure source)
    {X W W' J K : Endpoint source} (G : Segment X J K) (passG : G.retention.Passive) (dim : J.n = K.n)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary a) (.ordinary a))
    (kept : J.AnchorsKept K G.earlier) (hXW : X.n ≤ W.n)
    (p : Retention W J) (pass : p.Passive) (out : Retention W' K) {js : List Instruction}
    (trace : p.Trace out (W'.instructions.drop W.path.length) js)
    (S : List Instruction) {d₁ N₂ M₁ K₁ N₃ : ℕ} (f' : PacketFormula d₁ N₂ M₁ K₁) (b₁ c₁ : Space N₃)
    (L₁ : Space N₃ ≃L[ℝ] Space N₃) {V : Endpoint source} {e l a' : ℕ} {z' : Fin V.n} (b' : Space a')
    (u : Space 1) (hV : V.n = a'+1) (hz : z'.val+1 = V.n) (hVd : V.d = W.d + S.length + 1)
    (hlen : S.length = X.n) (habs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    (stores : ∀ t < S.length, ∃ i, S[t]? = some i ∧ i.StoresInput ((W.n - X.n) + 0 + t))
    {k₁ k₂ k₃ : ℕ}
    (list : W'.instructions.drop W.path.length = thicknessListR S f' b₁ c₁ L₁ V e l a' z' b' u k₁ k₂ k₃)
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J) :
    ∃ v : StageWidth K, HEq v.exponent w.exponent ∧ v.Regular K ∧ v.moderateUnit K ∧
      Set.EqOn (v.current K) (w.current J ∘ G.atStart) K.field.core.realDomain := by
  have instrK : K.instructions = J.instructions ++ js := trace.instructions.1
  have traceP := trace.padded
  rw [list] at traceP
  obtain ⟨X₂,V₂,W₂,S',f'',c'',L'',a'',z'',b'',k₁',k₂',k₃',hV₂,hz₂,_,_,hVX,hlen',habs',hjs,
    h₁,h₂,h₃,h₄,iS,iA,iC,iT⟩ :=
    traceP.stored_thickness_listR pass S habs f' b₁ c₁ L₁ b' u hV hz hVd
  have traceS := traceP
  rw [thicknessListR_stores_split] at traceS
  have stores' := traceS.front_stores pass S habs stores
  have hWJ : W.n ≤ J.n := by simpa using Fintype.card_le_of_embedding p.ordinary
  have hlenJ : J.instructions.length = J.path.length := by simp [Endpoint.instructions]
  rw [List.append_assoc] at iS
  refine G.replayed_thickness_width_of_tail calculus passG dim keep kept ?_
    (S' ++ List.replicate (k₁'+1) .select) ?_ h₁ h₂ h₃ h₄ iS f'' c'' L''
    iA b'' u hV₂ hz₂ hVX iC _ iT ?_ w reg paid
  · intro t ht
    obtain ⟨i,hi,st⟩ := stores' t (by omega)
    refine ⟨i,?_,?_⟩
    · rw [instrK,List.getElem?_append_right (show J.instructions.length ≤ J.path.length + t by omega),
        hlenJ,Nat.add_sub_cancel_left]
      exact hi
    · have shift : (J.n - W.n) + ((W.n - X.n) + 0) + t = (J.n - X.n) + t := by omega
      rw [← shift]
      exact st
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨_,_,_,_,_,rfl⟩ := habs' i hi
      trivial
    · rw [(List.mem_replicate.mp hi).2]
      trivial
  · intro i hi
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hi
    rcases hi with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> trivial

#print axioms thicknessListR_stores_split
#print axioms thicknessListR_mem
#print axioms thicknessListR_keepsRoom
#print axioms adjust_mem_thicknessListR
#print axioms absorb_mem_thicknessListR
#print axioms thicknessListR_selects
#print axioms Retention.PaddedTrace.front_stores
#print axioms Segment.block_thickness_listR
#print axioms Segment.replayed_block_widthR

/-! ## Replayable changes through a lifted replay -/

/-- An operation paired with a passive store of values is a passive store of
values. -/
theorem Retention.step_passive_right {E D : Endpoint source} {p : Retention E D} {i : Instruction}
    {q : ℕ} {r : Space q} (st : p.step i (.passive r)) : ∃ (q' : ℕ) (r' : Space q'), i = .passive r' := by
  rcases st with ⟨_,_,bad⟩ | ⟨_,_,_,_,_,bad,_⟩ | ⟨q',r',hi,_⟩ |
    ⟨_,_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,_,bad,_,_⟩ | ⟨_,bad⟩ | ⟨_,bad⟩
  all_goals first | exact ⟨q',r',hi⟩ | cases bad

/-- A change replayed by a lifted change is replayable when the old change is. -/
theorem LiftedRetestedChange.replayable {e M K m' k' : ℕ} {c : Change m' k'} {d : Change M K}
    (h : LiftedRetestedChange source e c d) (hc : c.Replayable) : d.Replayable := by
  obtain ⟨pairs, _, _, structural, _, _⟩ := h
  have hcs : c.Structural := by
    cases c <;> first | trivial | exact False.elim hc
  have hd : d.Structural := structural.mp hcs
  cases d with
  | block dd b root fs idx =>
    exfalso
    change List.Forall₂ _ c.instructions (Instruction.passive root :: ((List.ofFn fun j => Instruction.absorb (fs j)) ++
      [.solve b root idx])) at pairs
    obtain ⟨i, is, li, _, hci⟩ := List.forall₂_cons_right_iff.mp pairs
    obtain ⟨_,_,_,_,_,_,_,_,_,st,_⟩ := li
    obtain ⟨q', r', rfl⟩ := Retention.step_passive_right st
    revert hci hc
    cases c <;> simp [Change.instructions, Replacement.regular, Replacement.withFresh, Change.Replayable]
  | restrict n =>
    exfalso
    change List.Forall₂ _ c.instructions [Instruction.restrict n] at pairs
    obtain ⟨i, is, li, _, hci⟩ := List.forall₂_cons_right_iff.mp pairs
    obtain ⟨_,_,_,_,_,_,_,_,_,st,_⟩ := li
    have notR : ∀ l, i ≠ .restrict l := by
      intro l hl
      subst hl
      revert hci hc
      cases c <;> simp [Change.instructions, Replacement.regular, Replacement.withFresh, Change.Replayable]
    exact Retention.step_not_restrict st notR n rfl
  | thickness => exact hd.elim
  | scaling => exact hd.elim
  | promotion => exact hd.elim
  | _ => trivial

/-- A lifted replay of replayable changes with quiet changes between consists
of structural replayable changes, with the same number of structural changes,
whose shapes keep the added ordinary inputs. -/
theorem LiftedReplay.paired_replayable {e M K M' K' : ℕ} {f : Fin K ↪o Fin K'}
    {Qd : Change M' K' → Prop} (quietOf : ∀ d, Qd d → d.Quiet) :
    {cs : List (Change M K)} → {ds : List (Change M' K')} →
    Retention.PairedPaths (LiftedReplay source e f) Qd cs ds → (∀ c ∈ cs, c.Replayable) →
      (∀ d ∈ ds, d.Replayable) ∧ (∀ d ∈ ds, d.Structural) ∧
      (cs.filterMap Change.shape).length = (ds.filterMap Change.shape).length ∧
      ∀ x < e, ∀ sh ∈ ds.filterMap Change.shape, sh.keeps (.ordinary x) (.ordinary x)
  | _, _, .nil, _ => ⟨by simp, by simp, rfl, by simp⟩
  | c :: cs, d :: ds, .pair head rest, reps => by
    obtain ⟨r₁, s₁, l₁, k₁⟩ := LiftedReplay.paired_replayable quietOf rest
      (fun c' hc' => reps c' (List.mem_cons_of_mem _ hc'))
    have rd : d.Replayable := head.1.replayable (reps c List.mem_cons_self)
    have sd : d.Structural := by
      cases d <;> first | trivial | exact False.elim rd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d' hd'
      rcases List.mem_cons.mp hd' with rfl | hd'
      · exact rd
      · exact r₁ d' hd'
    · intro d' hd'
      rcases List.mem_cons.mp hd' with rfl | hd'
      · exact sd
      · exact s₁ d' hd'
    · have iso := head.1.2.1
      cases hc : c.shape <;> cases hd : d.shape <;> rw [hc,hd] at iso <;>
        simp only [List.filterMap_cons,hc,hd,List.length_cons,l₁] <;> simp at iso
    · intro x hx sh hsh
      rw [List.filterMap_cons] at hsh
      cases hd : d.shape with
      | none =>
        rw [hd] at hsh
        exact k₁ x hx sh hsh
      | some sh' =>
        rw [hd] at hsh
        rcases List.mem_cons.mp hsh with rfl | hsh
        · exact head.1.2.2.2.2.2 x hx sh hd
        · exact k₁ x hx sh hsh
  | cs, d :: ds, .quiet q rest, reps => by
    obtain ⟨r₁, s₁, l₁, k₁⟩ := LiftedReplay.paired_replayable quietOf rest reps
    have qd := quietOf d q
    have none : d.shape = none := Change.shape_of_quiet qd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d' hd'
      rcases List.mem_cons.mp hd' with rfl | hd'
      · cases d' <;> first | trivial | exact False.elim qd
      · exact r₁ d' hd'
    · intro d' hd'
      rcases List.mem_cons.mp hd' with rfl | hd'
      · cases d' <;> first | trivial | exact False.elim qd
      · exact s₁ d' hd'
    · simp only [List.filterMap_cons, none, l₁]
    · intro x hx sh hsh
      simp only [List.filterMap_cons, none] at hsh
      exact k₁ x hx sh hsh

#print axioms Retention.step_passive_right
#print axioms LiftedRetestedChange.replayable
#print axioms LiftedReplay.paired_replayable

end Hilbert16.CleanRoom
