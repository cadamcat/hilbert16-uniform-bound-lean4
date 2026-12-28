import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.NormalizationStep
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedRootLimit
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessMap
import Hilbert16.CleanRoom.ThicknessSample
import Hilbert16.CleanRoom.ThicknessStep
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.TrialEquation
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.CleanRoom.WidthSlots
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The thickness change carries its anchors

The new anchors keep the lower and free inputs of the old anchors and take
the law as their passive value, and the solved transverse coordinate at
them tends to zero. With a law that makes the stored width equation vanish
at every anchor, the coordinate map of the thickness change carries the new
anchors to the old ones.
Source: `05-elimination.tex:233–262,295–308,345–352,389–400,917–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The anchor index along five consecutive steps composes. -/
theorem Endpoint.indexAt_chain5 {E₀ E₁ E₂ E₃ E₄ E₅ : Endpoint source}
    (h01 : E₀.Earlier E₁) (h12 : E₁.Earlier E₂) (h23 : E₂.Earlier E₃) (h34 : E₃.Earlier E₄)
    (h45 : E₄.Earlier E₅) {f₁ f₂ f₃ f₄ f₅ : ℕ → ℕ}
    (e01 : E₀.indexAt E₁ h01 = f₁) (e12 : E₁.indexAt E₂ h12 = f₂) (e23 : E₂.indexAt E₃ h23 = f₃)
    (e34 : E₃.indexAt E₄ h34 = f₄) (e45 : E₄.indexAt E₅ h45 = f₅) (h : E₀.Earlier E₅) :
    E₀.indexAt E₅ h = f₁ ∘ f₂ ∘ f₃ ∘ f₄ ∘ f₅ := by
  have t₅ := Endpoint.indexAt_trans (((h01.trans h12).trans h23).trans h34) h45
  have t₄ := Endpoint.indexAt_trans ((h01.trans h12).trans h23) h34
  have t₃ := Endpoint.indexAt_trans (h01.trans h12) h23
  have t₂ := Endpoint.indexAt_trans h01 h12
  rw [e45] at t₅
  rw [e34] at t₄
  rw [e23] at t₃
  rw [e01, e12] at t₂
  rw [t₂] at t₃
  rw [t₃] at t₄
  rw [t₄] at t₅
  exact t₅

/-- The anchor index through a last step composes. -/
theorem Endpoint.indexAt_last {E₀ E₄ E₅ : Endpoint source} (h04 : E₀.Earlier E₄)
    (h45 : E₄.Earlier E₅) {f : ℕ → ℕ} (e45 : E₄.indexAt E₅ h45 = f) (h : E₀.Earlier E₅) :
    E₀.indexAt E₅ h = E₀.indexAt E₄ h04 ∘ f := by
  have t := Endpoint.indexAt_trans h04 h45
  rw [e45] at t
  exact t

namespace StageHistory

variable {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- The thickness change as one history segment, with its coordinate map:
it keeps the lower and the free inputs, and the old transverse coordinate
satisfies the stored width equation on the room.
Source: `05-elimination.tex:233–262,295–308,345–352,917–926`. -/
theorem thickness_step_anchored (calculus : Packages.FormulaPacketClosure source)
    (v : StageWidth H.endpoint) (hv : v.Regular H.endpoint) (power : ℕ) (hp : 0 < power)
    (u : Space 1) (law : Space ((n + 1) + K) → Space 1)
    (hlaw : Tendsto (fun a => law (B.point a)) atTop (𝓝 u)) :
    ∃ (Tag' : Type) (D' : ℕ) (Y' : Fin (D' + 1) → RealPacketField Tag' G (n + 1) (Fin.append b u))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (S : Segment H.endpoint H.endpoint H'.endpoint),
      S.retention = Retention.identity H.endpoint ∧ S.Plain ∧
      S.changes = [.thickness b u ⟨v, power, hp⟩] ∧
      (∀ (j : ℕ) (c : Change M K), S.changes[j]? = some c → S.validChange j c) ∧
      (∀ (x : Space ((n + 1) + K)) (j : Fin n),
        H.endpoint.inputAt H'.endpoint S.earlier x (Fin.castAdd K (Fin.castAdd 1 j)) =
          x (Fin.castAdd K (Fin.castAdd 1 j))) ∧
      (∀ (x : Space ((n + 1) + K)) (i : Fin K),
        H.endpoint.inputAt H'.endpoint S.earlier x (Fin.natAdd (n + 1) i) =
          x (Fin.natAdd (n + 1) i)) ∧
      (∀ x ∈ H'.endpoint.field.core.realDomain,
        H.endpoint.inputAt H'.endpoint S.earlier x (Fin.castAdd K (Fin.last n)) =
          H.value v.formula (H.endpoint.inputAt H'.endpoint S.earlier x) ^ power *
            x (Fin.castAdd K (Fin.last n))) ∧
      ((∀ᶠ a in atTop, B.point a (Fin.castAdd K (Fin.last n)) =
          H.value v.formula (B.point a) ^ power * law (B.point a) 0) →
        H.endpoint.AnchorsKept H'.endpoint S.earlier) ∧
      (∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        RoomIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint S.earlier) pw
          (frozenSlice free H'.endpoint.anchors.point) H'.endpoint.field.core.realDomain) ∧
      (∃ jv : Fin (D' + 1), ∀ x ∈ H'.endpoint.field.core.realDomain,
        (Y' jv).value x = H.value v.formula (H.endpoint.inputAt H'.endpoint S.earlier x)) ∧
      (∀ᶠ a in atTop,
        (∀ j : Fin n, H'.endpoint.anchors.point a (Fin.castAdd K (Fin.castAdd 1 j)) =
          B.point (H.endpoint.indexAt H'.endpoint S.earlier a) (Fin.castAdd K (Fin.castAdd 1 j))) ∧
        (∀ i : Fin K, H'.endpoint.anchors.point a (Fin.natAdd (n + 1) i) =
          B.point (H.endpoint.indexAt H'.endpoint S.earlier a) (Fin.natAdd (n + 1) i)) ∧
        H'.endpoint.anchors.point a (Fin.castAdd K (Fin.last n)) =
          law (B.point (H.endpoint.indexAt H'.endpoint S.earlier a)) 0) ∧
      Tendsto (fun a => H.endpoint.inputAt H'.endpoint S.earlier (H'.endpoint.anchors.point a)
        (Fin.castAdd K (Fin.last n))) atTop (𝓝 0) := by
  -- store the width
  obtain ⟨ok₁, pos₁, stored₁, -, -, coeff₁, -⟩ := hv.store calculus
  let H₁ := H.absorb v.formula hv.admissible ok₁ pos₁ stored₁
  -- the ratio read from the stored anchors
  let ratio : ℕ → Space 1 := fun a => law (H₁.endpoint.anchors.point a)
  have hu : Tendsto ratio atTop (𝓝 u) := hlaw.comp (tendsto_add_atTop_nat _)
  -- insert the new variable
  obtain ⟨ok₂, points₂⟩ := H₁.passive_step (calculus.1 H₁.endpoint).2.1 u ratio hu
  let M₁ := Move.passive (Fin.append b (0 : Space 1)) u ratio hu
  let H₂ := H₁.move M₁ ok₂ points₂
  -- move it before the width
  obtain ⟨ok₃, points₃⟩ := H₂.affine_step (calculus.1 H₂.endpoint).2.1
    (Fin.append (Fin.append b u) (0 : Space 1)) (Replacement.swap n)
  let M₂ := Move.affine (Fin.append (Fin.append b (0 : Space 1)) u)
    (Fin.append (Fin.append b u) (0 : Space 1)) (Replacement.swap n)
  let H₃ := H₂.move M₂ ok₃ points₃
  -- the stored width stays strict
  have strict₁ : PacketFormula.StrictArray (H₁.endpoint.slots (Fin.last (D + 1))) := by
    intro sign μ le
    rcases le.eq_or_lt with rfl | lt
    · exact coeff₁ sign
    · exact H₁.positive _ sign μ lt
  have strict₃ : PacketFormula.StrictArray (H₃.endpoint.slots (Fin.last (D + 1))) :=
    Move.slots_strict M₂ _ ok₃ _ (Move.slots_strict M₁ _ ok₂ _ strict₁)
  -- store the width equation
  let g := Replacement.widthEquation (D + 1) n M K power
  have adm : Stage.wellFormed H₃.endpoint.slots H₃.endpoint.anchors g :=
    Replacement.widthEquation_admissible power
  obtain ⟨ok₄, -, storable₄⟩ := (calculus.1 H₃.endpoint).1 g adm
  have pos₄ : ((H₃.packet g).get ok₄).Positive :=
    Replacement.widthEquation_positive H₃.endpoint.slots H₃.endpoint.anchors power
      strict₃.positive (Option.some_get ok₄).symm
  have stored₄ := (storable₄ pos₄).1
  let H₄ := H₃.absorb g adm ok₄ pos₄ stored₄
  -- solve it for the width
  have coeff₄ := Replacement.widthEquation_coefficient H₃.endpoint.slots H₃.endpoint.anchors
    power hp strict₃ (Option.some_get ok₄).symm
  have reg : Stage.Regular H₄.endpoint.slots (fun _ : Fin 1 => Fin.last (D + 1 + 1)) :=
    Stage.regular_of_last H₄.endpoint.slots (Fin.last (D + 1 + 1)) fun sign =>
      (congrArg (fun a => (a sign).coeff 0) (H₃.appended_array g adm ok₄ pos₄ stored₄)).trans
        (coeff₄ sign)
  obtain ⟨-, ok₅, s, strict, along⟩ := calculus.2.1 (l := n + 1) (q := 1) H₄ _ reg
  let H₅ := H₄.implicit _ reg ok₅ s strict along
  -- the segment
  have earlier : H.endpoint.Earlier H₅.endpoint :=
    ((((H.storeSegment v.formula hv.admissible ok₁ pos₁ stored₁).earlier.trans
      (H₁.move_earlier M₁ ok₂ points₂)).trans (H₂.move_earlier M₂ ok₃ points₃)).trans
      (H₃.storeSegment g adm ok₄ pos₄ stored₄).earlier).trans
      (H₄.implicit_earlier _ reg ok₅ s strict along)
  have expands : H.endpoint.instructions ++
      (Change.thickness b u ⟨v, power, hp⟩ : Change M K).instructions = H₅.endpoint.instructions := by
    rw [H₄.implicit_instructions _ reg ok₅ s strict along, H₃.absorb_instructions g adm ok₄ pos₄ stored₄,
      H₂.move_instructions M₂ ok₃ points₃, H₁.move_instructions M₁ ok₂ points₂,
      H.absorb_instructions v.formula hv.admissible ok₁ pos₁ stored₁]
    simp only [List.append_assoc, List.singleton_append]
    rfl
  let S := Segment.single earlier rfl rfl (Change.thickness b u ⟨v, power, hp⟩) expands
  have plain : S.Plain := Segment.single_plain _ _ _ _ _
  have changes : S.changes = [Change.thickness b u ⟨v, power, hp⟩] :=
    Segment.single_changes _ _ _ _ _
  have valid : ∀ (j : ℕ) (c : Change M K), S.changes[j]? = some c → S.validChange j c := by
    intro j c hc
    change ([Change.thickness b u ⟨v, power, hp⟩] : List (Change M K))[j]? = some c at hc
    rcases j with _ | j
    · have hc' : Change.thickness b u ⟨v, power, hp⟩ = c := Option.some.inj hc
      subst hc'
      simp only [Segment.validChange]
      rw [Segment.stage_zero_ThicknessStep]
      exact ⟨v, HEq.rfl, hv⟩
    · simp at hc
  -- the step maps
  have h01 := (H.storeSegment v.formula hv.admissible ok₁ pos₁ stored₁).earlier
  have e01 := H.absorb_inputAt v.formula hv.admissible ok₁ pos₁ stored₁ h01
  have h12 := H₁.move_earlier M₁ ok₂ points₂
  have e12 := H₁.move_inputAt M₁ ok₂ points₂ h12
  have h23 := H₂.move_earlier M₂ ok₃ points₃
  have e23 := H₂.move_inputAt M₂ ok₃ points₃ h23
  have h34 := (H₃.storeSegment g adm ok₄ pos₄ stored₄).earlier
  have e34 := H₃.absorb_inputAt g adm ok₄ pos₄ stored₄ h34
  have h45 := H₄.implicit_earlier _ reg ok₅ s strict along
  have e45 := H₄.implicit_inputAt _ reg ok₅ s strict along h45
  let J := Option.get _ ok₅
  have chain : ∀ x : Space ((n + 1) + K), H.endpoint.inputAt H₅.endpoint earlier x =
      M₁.input K (M₂.input K (J.input x)) := fun x =>
    Endpoint.inputAt_chain5 h01 h12 h23 h34 h45 e01 e12 e23 e34 e45 earlier x
  refine ⟨_, _, _, _, H₅, S, rfl, plain, changes, valid, fun x j => ?_, fun x i => ?_, fun x hx => ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · change H.endpoint.inputAt H₅.endpoint earlier x _ = _
    rw [chain]
    refine (thickness_lower (K := K) b u ratio hu (J.input x) j).trans ?_
    simp only [J, Stage.Solution.input, realOrdinaryGraphInput, Fin.append_left, packetOrdinaryInput]
  · change H.endpoint.inputAt H₅.endpoint earlier x _ = _
    rw [chain]
    exact (thickness_free (K := K) b u ratio hu (J.input x) i).trans (Stage.Solution.input_free _ x i)
  · have cx : H.endpoint.inputAt H₅.endpoint earlier x = M₁.input K (M₂.input K (J.input x)) :=
      chain x
    have hz : J.input x ∈ H₄.endpoint.field.core.realDomain := (J.actual 0 hx).1
    have zero : (H₄.endpoint.slots (Fin.last (D + 1 + 1))).value (J.input x) = 0 :=
      J.equations_zero hx 0
    -- the stored width equation at the solved input
    have at₄ : H₄.endpoint.instructions[H₃.endpoint.instructions.length]? = some (.absorb g) := by
      change (H₃.absorb g adm ok₄ pos₄ stored₄).endpoint.instructions[_]? = _
      rw [H₃.absorb_instructions g adm ok₄ pos₄ stored₄]
      simp
    have eq₄ : (H₄.endpoint.slots (Fin.last (D + 1 + 1))).value (J.input x) =
        H₃.value g (J.input x) :=
      (Endpoint.Earlier.stored h34 g at₄ (Fin.last (D + 1 + 1)) rfl (J.input x) hz).trans
        (congrArg (H₃.value g) (congrFun e34 (J.input x)))
    -- the stored width at the old chart
    have hz₃ : J.input x ∈ H₃.endpoint.field.core.realDomain :=
      (congrArg (· ∈ H₃.endpoint.field.core.realDomain) (congrFun e34 (J.input x))).mp
        (Endpoint.Earlier.inside h34 (J.input x) hz)
    have at₃ : H₃.endpoint.instructions[H.endpoint.instructions.length]? =
        some (.absorb v.formula) := by
      change (H₂.move M₂ ok₃ points₃).endpoint.instructions[_]? = _
      rw [H₂.move_instructions M₂ ok₃ points₃, H₁.move_instructions M₁ ok₂ points₂,
        H.absorb_instructions v.formula hv.admissible ok₁ pos₁ stored₁]
      simp
      try rfl
    have h03 : H.endpoint.Earlier H₃.endpoint := (h01.trans h12).trans h23
    have eq₃ : (H₃.endpoint.slots (Fin.last (D + 1))).value (J.input x) =
        H.value v.formula (M₁.input K (M₂.input K (J.input x))) :=
      (Endpoint.Earlier.stored h03 v.formula at₃ (Fin.last (D + 1)) rfl (J.input x) hz₃).trans
        (congrArg (H.value v.formula) (Endpoint.inputAt_chain3 h01 h12 h23 e01 e12 e23 h03 _))
    -- evaluate the width equation
    have value : H₃.value g (J.input x) = J.input x (Fin.castAdd K (Fin.last (n + 1))) +
        (-1) * ((H₃.endpoint.slots (Fin.last (D + 1))).value (J.input x) ^ power *
          J.input x (Fin.castAdd K (Replacement.fresh n))) := by
      simp only [StageHistory.value, PacketFormula.value, g, Replacement.widthEquation,
        PacketFormula.diff, PacketFormula.eval, PacketFormula.eval_power]
      rfl
    have h1 : J.input x (Fin.castAdd K (Fin.last (n + 1))) =
        (H₃.endpoint.slots (Fin.last (D + 1))).value (J.input x) ^ power *
          J.input x (Fin.castAdd K (Replacement.fresh n)) := by
      linarith [zero, eq₄, value]
    have trans₁ : M₁.input K (M₂.input K (J.input x)) (Fin.castAdd K (Fin.last n)) =
        J.input x (Fin.castAdd K (Fin.last (n + 1))) := thickness_transverse b u ratio hu (J.input x)
    have fresh₁ : J.input x (Fin.castAdd K (Replacement.fresh n)) = x (Fin.castAdd K (Fin.last n)) := by
      show Stage.Solution.input J x (Fin.castAdd K (Fin.castAdd 1 (Fin.last n))) = _
      simp only [Stage.Solution.input, realOrdinaryGraphInput, Fin.append_left, packetOrdinaryInput]
      rfl
    calc H.endpoint.inputAt H₅.endpoint earlier x (Fin.castAdd K (Fin.last n))
        = M₁.input K (M₂.input K (J.input x)) (Fin.castAdd K (Fin.last n)) := congrFun cx _
      _ = J.input x (Fin.castAdd K (Fin.last (n + 1))) := trans₁
      _ = (H₃.endpoint.slots (Fin.last (D + 1))).value (J.input x) ^ power *
            J.input x (Fin.castAdd K (Replacement.fresh n)) := h1
      _ = H.value v.formula (M₁.input K (M₂.input K (J.input x))) ^ power *
            x (Fin.castAdd K (Fin.last n)) := congrArg₂ (fun a c => a ^ power * c) eq₃ fresh₁
      _ = H.value v.formula (H.endpoint.inputAt H₅.endpoint earlier x) ^ power *
            x (Fin.castAdd K (Fin.last n)) :=
          congrArg (fun y => H.value v.formula y ^ power * x (Fin.castAdd K (Fin.last n))) cx.symm
  · intro calibrated
    have k01 := H.absorb_anchorsKept v.formula hv.admissible ok₁ pos₁ stored₁ h01
    have k12 := H₁.move_anchorsKept M₁ ok₂ points₂
      (fun a => Move.input_sample_passive (k := K) _ _ _ _ _ a) h12
    have k23 := H₂.move_anchorsKept M₂ ok₃ points₃
      (fun a => Move.input_sample_affine (k := K) _ _ _ _ a) h23
    have k34 := H₃.absorb_anchorsKept g adm ok₄ pos₄ stored₄ h34
    have h04 : H.endpoint.Earlier H₄.endpoint := ((h01.trans h12).trans h23).trans h34
    have k04 : H.endpoint.AnchorsKept H₄.endpoint h04 := ((k01.trans k12).trans k23).trans k34
    have h03 : H.endpoint.Earlier H₃.endpoint := (h01.trans h12).trans h23
    have at₄ : H₄.endpoint.instructions[H₃.endpoint.instructions.length]? = some (.absorb g) := by
      change (H₃.absorb g adm ok₄ pos₄ stored₄).endpoint.instructions[_]? = _
      rw [H₃.absorb_instructions g adm ok₄ pos₄ stored₄]
      simp
    have at₃ : H₃.endpoint.instructions[H.endpoint.instructions.length]? =
        some (.absorb v.formula) := by
      change (H₂.move M₂ ok₃ points₃).endpoint.instructions[_]? = _
      rw [H₂.move_instructions M₂ ok₃ points₃, H₁.move_instructions M₁ ok₂ points₂,
        H.absorb_instructions v.formula hv.admissible ok₁ pos₁ stored₁]
      simp
      try rfl
    have m₃ : H₃.endpoint.anchors.point = M₂.sample K H₂.endpoint.anchors.point :=
      H₂.move_anchors M₂ ok₃ points₃
    have m₂ : H₂.endpoint.anchors.point = M₁.sample K H₁.endpoint.anchors.point :=
      H₁.move_anchors M₁ ok₂ points₂
    have tend := (Endpoint.indexAt_strictMono h04).tendsto_atTop
    have zero₄ : ∀ᶠ a in atTop, ∀ i : Fin 1,
        (H₄.endpoint.slots ((fun _ : Fin 1 => Fin.last (D + 1 + 1)) i)).value
          (H₄.endpoint.anchors.point a) = 0 := by
      filter_upwards [k04, tend.eventually calibrated] with a ka ca i
      have ca' : B.point (H.endpoint.indexAt H₄.endpoint h04 a) (Fin.castAdd K (Fin.last n)) =
          H.value v.formula (B.point (H.endpoint.indexAt H₄.endpoint h04 a)) ^ power *
            law (B.point (H.endpoint.indexAt H₄.endpoint h04 a)) 0 := ca
      have hz : H₄.endpoint.anchors.point a ∈ H₄.endpoint.field.core.realDomain :=
        H₄.endpoint.anchors.admissible a
      have hz₃ : H₄.endpoint.anchors.point a ∈ H₃.endpoint.field.core.realDomain :=
        (congrArg (· ∈ H₃.endpoint.field.core.realDomain) (congrFun e34 _)).mp
          (Endpoint.Earlier.inside h34 _ hz)
      have eq4 : (H₄.endpoint.slots (Fin.last (D + 1 + 1))).value (H₄.endpoint.anchors.point a) =
          H₃.value g (H₄.endpoint.anchors.point a) :=
        (Endpoint.Earlier.stored h34 g at₄ (Fin.last (D + 1 + 1)) rfl _ hz).trans
          (congrArg (H₃.value g) (congrFun e34 _))
      have pre : M₁.input K (M₂.input K (H₄.endpoint.anchors.point a)) =
          B.point (H.endpoint.indexAt H₄.endpoint h04 a) :=
        (Endpoint.inputAt_chain4 h01 h12 h23 h34 e01 e12 e23 e34 h04 _).symm.trans ka
      have eq3 : (H₃.endpoint.slots (Fin.last (D + 1))).value (H₄.endpoint.anchors.point a) =
          H.value v.formula (B.point (H.endpoint.indexAt H₄.endpoint h04 a)) :=
        ((Endpoint.Earlier.stored h03 v.formula at₃ (Fin.last (D + 1)) rfl _ hz₃).trans
          (congrArg (H.value v.formula)
            (Endpoint.inputAt_chain3 h01 h12 h23 e01 e12 e23 h03 _))).trans
          (congrArg (H.value v.formula) pre)
      have zw : H₄.endpoint.anchors.point a (Fin.castAdd K (Fin.last (n + 1))) =
          B.point (H.endpoint.indexAt H₄.endpoint h04 a) (Fin.castAdd K (Fin.last n)) :=
        (thickness_transverse b u ratio hu _).symm.trans (congrFun pre _)
      have i₄ : H₄.endpoint.anchors.point a =
          H₃.endpoint.anchors.point (H₃.endpoint.indexAt H₄.endpoint h34 a) := by
        rw [H₃.absorb_indexAt g adm ok₄ pos₄ stored₄ h34]
        rfl
      have moved : H₄.endpoint.anchors.point a =
          M₂.sample K (M₁.sample K H₁.endpoint.anchors.point)
            (H₃.endpoint.indexAt H₄.endpoint h34 a) := by
        rw [i₄, m₃, m₂]
      have s₂ : M₂.input K (M₂.sample K (M₁.sample K H₁.endpoint.anchors.point)
          (H₃.endpoint.indexAt H₄.endpoint h34 a)) =
          M₁.sample K H₁.endpoint.anchors.point (H₃.endpoint.indexAt H₄.endpoint h34 a) :=
        Move.input_sample_affine _ _ _ _ _
      have s₁ : M₁.input K (M₁.sample K H₁.endpoint.anchors.point
          (H₃.endpoint.indexAt H₄.endpoint h34 a)) =
          H₁.endpoint.anchors.point (H₃.endpoint.indexAt H₄.endpoint h34 a) :=
        Move.input_sample_passive _ _ _ _ _ _
      have back : H₁.endpoint.anchors.point (H₃.endpoint.indexAt H₄.endpoint h34 a) =
          B.point (H.endpoint.indexAt H₄.endpoint h04 a) := by
        rw [← pre, moved, s₂, s₁]
      have zf : H₄.endpoint.anchors.point a (Fin.castAdd K (Replacement.fresh n)) =
          law (B.point (H.endpoint.indexAt H₄.endpoint h04 a)) 0 := by
        rw [moved]
        exact (thickness_sample_fresh b u ratio hu H₁.endpoint.anchors.point _).trans
          (congrArg (fun y => law y 0) back)
      have value : H₃.value g (H₄.endpoint.anchors.point a) =
          H₄.endpoint.anchors.point a (Fin.castAdd K (Fin.last (n + 1))) +
          (-1) * ((H₃.endpoint.slots (Fin.last (D + 1))).value (H₄.endpoint.anchors.point a) ^
            power * H₄.endpoint.anchors.point a (Fin.castAdd K (Replacement.fresh n))) := by
        simp only [StageHistory.value, PacketFormula.value, g, Replacement.widthEquation,
          PacketFormula.diff, PacketFormula.eval, PacketFormula.eval_power]
        first
        | rfl
        | (rw [PacketFormula.eval_power]; rfl)
        | (erw [PacketFormula.eval_power]; rfl)
        | (congr 1; congr 1; congr 1; exact PacketFormula.eval_power _)
      show (H₄.endpoint.slots (Fin.last (D + 1 + 1))).value (H₄.endpoint.anchors.point a) = 0
      rw [eq4, value, eq3, zw, zf, ca']
      ring
    exact k04.trans (H₄.implicit_anchorsKept _ reg ok₅ s strict along zero₄ h45)
  · intro k' free ρ pw unit room
    have kept₁ : ∀ a, M₁.input K (M₁.sample K H₁.endpoint.anchors.point a) =
        H₁.endpoint.anchors.point a := fun a => Move.input_sample_passive (k := K) _ _ _ _ _ a
    have kept₂ : ∀ a, M₂.input K (M₂.sample K H₂.endpoint.anchors.point a) =
        H₂.endpoint.anchors.point a := fun a => Move.input_sample_affine (k := K) _ _ _ _ a
    have R₁ := H.roomIn_absorb v.formula hv.admissible ok₁ pos₁ stored₁ room unit
    have R₂ := H₁.roomIn_move M₁ ok₂ points₂ kept₁ R₁
      (Eventually.of_forall fun i => frozen_move_into (n := n + 1) (l := n + 1 + 1) (k := K) M₁
        free H₁.endpoint.anchors.point H₂.endpoint.anchors.point
        (H₁.move_anchors M₁ ok₂ points₂) kept₁ i)
      ((tendsto_add_atTop_nat _).eventually unit)
    have R₃ := H₂.roomIn_move M₂ ok₃ points₃ kept₂ R₂
      (Eventually.of_forall fun i => frozen_move_into (n := n + 1 + 1) (l := n + 1 + 1) (k := K) M₂
        free H₂.endpoint.anchors.point H₃.endpoint.anchors.point
        (H₂.move_anchors M₂ ok₃ points₃) kept₂ i)
      ((tendsto_add_atTop_nat _).eventually unit)
    have R₄ := H₃.roomIn_absorb g adm ok₄ pos₄ stored₄ R₃ ((tendsto_add_atTop_nat _).eventually unit)
    have R₅ := H₄.roomIn_implicit _ reg ok₅ s strict along R₄
      (Eventually.of_forall fun i => frozen_implicit_into (n := n + 1) (q := 1) (k := K)
        free H₄.endpoint.anchors.point s H₅.endpoint.anchors.point
        (H₄.implicit_anchors _ reg ok₅ s strict along) i)
      (((tendsto_add_atTop_nat _).comp (tendsto_add_atTop_nat _)).eventually unit)
    have hidx := Endpoint.indexAt_chain5 h01 h12 h23 h34 h45
      (H.absorb_indexAt v.formula hv.admissible ok₁ pos₁ stored₁ h01)
      (H₁.move_indexAt M₁ ok₂ points₂ h12) (H₂.move_indexAt M₂ ok₃ points₃ h23)
      (H₃.absorb_indexAt g adm ok₄ pos₄ stored₄ h34)
      (H₄.implicit_indexAt _ reg ok₅ s strict along h45) earlier
    exact (congrArg (fun f => RoomIn H₅.endpoint.anchors.point (ρ ∘ f) pw
      (frozenSlice free H₅.endpoint.anchors.point) H₅.endpoint.field.core.realDomain)
      hidx).mpr R₅
  · refine ⟨⟨D + 1, by first | omega | (dsimp only [StageHistory.endpoint]; omega)⟩, fun x hx => ?_⟩
    have at₅ : H₅.endpoint.instructions[H.endpoint.instructions.length]? =
        some (.absorb v.formula) := by
      change (H₄.implicit _ reg ok₅ s strict along).endpoint.instructions[_]? = _
      rw [H₄.implicit_instructions _ reg ok₅ s strict along,
        H₃.absorb_instructions g adm ok₄ pos₄ stored₄, H₂.move_instructions M₂ ok₃ points₃,
        H₁.move_instructions M₁ ok₂ points₂,
        H.absorb_instructions v.formula hv.admissible ok₁ pos₁ stored₁]
      simp
      try rfl
    exact Endpoint.Earlier.stored earlier v.formula at₅ _ rfl x hx
  · -- the new anchors keep the lower and free inputs and take the law
    have k01 := H.absorb_anchorsKept v.formula hv.admissible ok₁ pos₁ stored₁ h01
    have k12 := H₁.move_anchorsKept M₁ ok₂ points₂
      (fun a => Move.input_sample_passive (k := K) _ _ _ _ _ a) h12
    have k23 := H₂.move_anchorsKept M₂ ok₃ points₃
      (fun a => Move.input_sample_affine (k := K) _ _ _ _ a) h23
    have k34 := H₃.absorb_anchorsKept g adm ok₄ pos₄ stored₄ h34
    have h04 : H.endpoint.Earlier H₄.endpoint := ((h01.trans h12).trans h23).trans h34
    have k04 : H.endpoint.AnchorsKept H₄.endpoint h04 := ((k01.trans k12).trans k23).trans k34
    have m₃ : H₃.endpoint.anchors.point = M₂.sample K H₂.endpoint.anchors.point :=
      H₂.move_anchors M₂ ok₃ points₃
    have m₂ : H₂.endpoint.anchors.point = M₁.sample K H₁.endpoint.anchors.point :=
      H₁.move_anchors M₁ ok₂ points₂
    have idx := Endpoint.indexAt_last h04 h45
      (H₄.implicit_indexAt _ reg ok₅ s strict along h45) S.earlier
    have anchor₅ : ∀ a, H₅.endpoint.anchors.point a =
        eraseGraphState (H₄.endpoint.anchors.point (s a)) :=
      fun a => congrFun (H₄.implicit_anchors _ reg ok₅ s strict along) a
    filter_upwards [strict.tendsto_atTop.eventually k04] with a ka
    have pre : M₁.input K (M₂.input K (H₄.endpoint.anchors.point (s a))) =
        B.point (H.endpoint.indexAt H₄.endpoint h04 (s a)) :=
      (Endpoint.inputAt_chain4 h01 h12 h23 h34 e01 e12 e23 e34 h04 _).symm.trans ka
    have i₄ : H₄.endpoint.anchors.point (s a) =
        H₃.endpoint.anchors.point (H₃.endpoint.indexAt H₄.endpoint h34 (s a)) := by
      rw [H₃.absorb_indexAt g adm ok₄ pos₄ stored₄ h34]
      rfl
    have moved : H₄.endpoint.anchors.point (s a) =
        M₂.sample K (M₁.sample K H₁.endpoint.anchors.point)
          (H₃.endpoint.indexAt H₄.endpoint h34 (s a)) := by
      rw [i₄, m₃, m₂]
    have s₂ : M₂.input K (M₂.sample K (M₁.sample K H₁.endpoint.anchors.point)
        (H₃.endpoint.indexAt H₄.endpoint h34 (s a))) =
        M₁.sample K H₁.endpoint.anchors.point (H₃.endpoint.indexAt H₄.endpoint h34 (s a)) :=
      Move.input_sample_affine _ _ _ _ _
    have s₁ : M₁.input K (M₁.sample K H₁.endpoint.anchors.point
        (H₃.endpoint.indexAt H₄.endpoint h34 (s a))) =
        H₁.endpoint.anchors.point (H₃.endpoint.indexAt H₄.endpoint h34 (s a)) :=
      Move.input_sample_passive _ _ _ _ _ _
    have back : H₁.endpoint.anchors.point (H₃.endpoint.indexAt H₄.endpoint h34 (s a)) =
        B.point (H.endpoint.indexAt H₄.endpoint h04 (s a)) := by
      rw [← pre, moved, s₂, s₁]
    refine (congrArg (fun f : ℕ → ℕ =>
      (∀ j : Fin n, H₅.endpoint.anchors.point a (Fin.castAdd K (Fin.castAdd 1 j)) =
        B.point (f a) (Fin.castAdd K (Fin.castAdd 1 j))) ∧
      (∀ i : Fin K, H₅.endpoint.anchors.point a (Fin.natAdd (n + 1) i) =
        B.point (f a) (Fin.natAdd (n + 1) i)) ∧
      H₅.endpoint.anchors.point a (Fin.castAdd K (Fin.last n)) = law (B.point (f a)) 0) idx).mpr ?_
    refine (congrArg (fun z : Space ((n + 1) + K) =>
      (∀ j : Fin n, z (Fin.castAdd K (Fin.castAdd 1 j)) =
        B.point (H.endpoint.indexAt H₄.endpoint h04 (s a)) (Fin.castAdd K (Fin.castAdd 1 j))) ∧
      (∀ i : Fin K, z (Fin.natAdd (n + 1) i) =
        B.point (H.endpoint.indexAt H₄.endpoint h04 (s a)) (Fin.natAdd (n + 1) i)) ∧
      z (Fin.castAdd K (Fin.last n)) =
        law (B.point (H.endpoint.indexAt H₄.endpoint h04 (s a))) 0) (anchor₅ a)).mpr ?_
    refine ⟨fun j => ?_, fun i => ?_, ?_⟩
    · refine Eq.trans ?_ (congrFun pre _)
      refine Eq.trans ?_ (thickness_lower (K := K) b u ratio hu _ j).symm
      exact Fin.append_left _ _ _
    · refine Eq.trans ?_ (congrFun pre _)
      refine Eq.trans ?_ (thickness_free (K := K) b u ratio hu _ i).symm
      exact Fin.append_right _ _ _
    · have e : H₄.endpoint.anchors.point (s a) (Fin.castAdd K (Replacement.fresh n)) =
          law (B.point (H.endpoint.indexAt H₄.endpoint h04 (s a))) 0 :=
        (congrArg (fun z => z (Fin.castAdd K (Replacement.fresh n))) moved).trans
          ((thickness_sample_fresh b u ratio hu H₁.endpoint.anchors.point _).trans
            (congrArg (fun y => law y 0) back))
      exact (Fin.append_left _ _ _).trans e
  · -- the solved transverse coordinate at the new anchors tends to zero
    have anchor₅ : ∀ a, H₅.endpoint.anchors.point a =
        eraseGraphState (H₄.endpoint.anchors.point (s a)) :=
      fun a => congrFun (H₄.implicit_anchors _ reg ok₅ s strict along) a
    have inside : ∀ᶠ a in atTop, H₅.endpoint.anchors.point a ∈ J.1.problem.sourceDomain := by
      filter_upwards [strict.tendsto_atTop.eventually (H₄.selected_graph_retained_tail _ reg ok₅)]
        with a ha
      refine (congrArg (· ∈ J.1.problem.sourceDomain) (anchor₅ a)).mpr ?_
      exact (congrArg (· ∈ J.1.problem.sourceDomain) (H₄.retainedTrialValues_eraseGraphState _)).mp ha
    have freeErase : ∀ z : Space (((n + 1) + 1) + K),
        packetFreeInput (eraseGraphState (n := n + 1) (q := 1) (k := K) z) = packetFreeInput z :=
      fun z => funext fun i => by simp only [packetFreeInput, eraseGraphState, Fin.append_right]
    have root := H₄.selected_root_tendsto _ reg ok₅ (reindex H₄.endpoint.anchors s strict)
      (y := fun a => H₅.endpoint.anchors.point a) inside H₅.endpoint.anchors.ordinary_converges
      (fun a => (congrArg packetFreeInput (anchor₅ a)).trans (freeErase _))
    have eval : ∀ x, H.endpoint.inputAt H₅.endpoint earlier x (Fin.castAdd K (Fin.last n)) =
        J.2.1.value x 0 := by
      intro x
      rw [chain x]
      refine (thickness_transverse (K := K) b u ratio hu (J.input x)).trans ?_
      show realOrdinaryGraphInput x (J.2.1.value x)
        (Fin.castAdd K (Fin.natAdd (n + 1) (0 : Fin 1))) = _
      exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ _)
    have lim : Tendsto (fun a => J.2.1.value (H₅.endpoint.anchors.point a) 0) atTop (𝓝 0) := by
      exact ((continuous_apply (0 : Fin 1)).tendsto (0 : Space 1)).comp root
    exact lim.congr fun a => (eval _).symm


end StageHistory

#print axioms Endpoint.indexAt_chain5
#print axioms Endpoint.indexAt_last
#print axioms StageHistory.thickness_step_anchored

end Hilbert16.CleanRoom
