import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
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
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessStep
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.CleanRoom.WidthSlots
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The coordinate map of the thickness change

The thickness change keeps every lower ordinary input and every free
input. The old transverse coordinate is the solved one, and on the room
it satisfies the stored width equation `w = v^power u`.
Source: `05-elimination.tex:233–262,295–308,345–352,917–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Replacement.swap_apply (n : ℕ) (x : Space (n + 2)) (i : Fin (n + 2)) :
    Replacement.swap n x i = x (Equiv.swap (Fin.last (n + 1)) (Fin.last n).castSucc i) := by
  first
  | (show Equiv.piCongrLeft (fun _ : Fin (n + 2) => ℝ)
        (Equiv.swap (Fin.last (n + 1)) (Fin.last n).castSucc) x i = _
     rw [Equiv.piCongrLeft_apply, eq_rec_constant, Equiv.symm_swap]; done)
  | (simp only [Replacement.swap, ContinuousLinearEquiv.piCongrLeft]
     rw [Equiv.piCongrLeft_apply, eq_rec_constant, Equiv.symm_swap]; done)
  | (change (Equiv.piCongrLeft (fun _ : Fin (n + 2) => ℝ)
        (Equiv.swap (Fin.last (n + 1)) (Fin.last n).castSucc)) x i = _
     simp)

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The input of a later prefix through three intermediate steps. -/
theorem Endpoint.inputAt_chain3 {E₀ E₁ E₂ E₃ : Endpoint source}
    (h01 : E₀.Earlier E₁) (h12 : E₁.Earlier E₂) (h23 : E₂.Earlier E₃)
    {f₁ : Space (E₁.n + E₁.k) → Space (E₀.n + E₀.k)} {f₂ : Space (E₂.n + E₂.k) → Space (E₁.n + E₁.k)}
    {f₃ : Space (E₃.n + E₃.k) → Space (E₂.n + E₂.k)}
    (e01 : E₀.inputAt E₁ h01 = f₁) (e12 : E₁.inputAt E₂ h12 = f₂) (e23 : E₂.inputAt E₃ h23 = f₃)
    (h03 : E₀.Earlier E₃) (x : Space (E₃.n + E₃.k)) :
    E₀.inputAt E₃ h03 x = f₁ (f₂ (f₃ x)) := by
  subst e01 e12 e23
  have c1 := Endpoint.inputAt_trans (h01.trans h12) h23
  have c2 := Endpoint.inputAt_trans h01 h12
  change E₀.inputAt E₃ ((h01.trans h12).trans h23) x = _
  rw [c1, Function.comp_apply, c2, Function.comp_apply]

/-- The input of a later prefix through five intermediate steps. -/
theorem Endpoint.inputAt_chain5 {E₀ E₁ E₂ E₃ E₄ E₅ : Endpoint source}
    (h01 : E₀.Earlier E₁) (h12 : E₁.Earlier E₂) (h23 : E₂.Earlier E₃) (h34 : E₃.Earlier E₄)
    (h45 : E₄.Earlier E₅)
    {f₁ : Space (E₁.n + E₁.k) → Space (E₀.n + E₀.k)} {f₂ : Space (E₂.n + E₂.k) → Space (E₁.n + E₁.k)}
    {f₃ : Space (E₃.n + E₃.k) → Space (E₂.n + E₂.k)} {f₄ : Space (E₄.n + E₄.k) → Space (E₃.n + E₃.k)}
    {f₅ : Space (E₅.n + E₅.k) → Space (E₄.n + E₄.k)}
    (e01 : E₀.inputAt E₁ h01 = f₁) (e12 : E₁.inputAt E₂ h12 = f₂) (e23 : E₂.inputAt E₃ h23 = f₃)
    (e34 : E₃.inputAt E₄ h34 = f₄) (e45 : E₄.inputAt E₅ h45 = f₅)
    (h05 : E₀.Earlier E₅) (x : Space (E₅.n + E₅.k)) :
    E₀.inputAt E₅ h05 x = f₁ (f₂ (f₃ (f₄ (f₅ x)))) := by
  have c1 := Endpoint.inputAt_trans (h01.trans h12 |>.trans h23 |>.trans h34) h45
  have c2 := Endpoint.inputAt_chain3 h01 h12 h23 e01 e12 e23 (h01.trans h12 |>.trans h23)
  have c3 := Endpoint.inputAt_trans (h01.trans h12 |>.trans h23) h34
  subst e34 e45
  change E₀.inputAt E₅ ((((h01.trans h12).trans h23).trans h34).trans h45) x = _
  rw [c1, Function.comp_apply, c3, Function.comp_apply, c2]

/-- The passive and affine inputs of the thickness change on its lower
coordinates. -/
theorem thickness_lower {n K : ℕ} (b : Space n) (u : Space 1) (ratio : ℕ → Space 1)
    (hu : Tendsto ratio atTop (𝓝 u)) (z : Space (((n + 1) + 1) + K)) (j : Fin n) :
    (Move.passive (Fin.append b (0 : Space 1)) u ratio hu).input K
      ((Move.affine (Fin.append (Fin.append b (0 : Space 1)) u)
        (Fin.append (Fin.append b u) (0 : Space 1)) (Replacement.swap n)).input K z)
        (Fin.castAdd K (Fin.castAdd 1 j)) = z (Fin.castAdd K (Fin.castAdd 1 (Fin.castAdd 1 j))) := by
  have ne₁ : (Fin.castAdd 1 (Fin.castAdd 1 j) : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_last] at this
    omega
  have ne₂ : (Fin.castAdd 1 (Fin.castAdd 1 j) : Fin (n + 2)) ≠ (Fin.last n).castSucc := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.coe_castSucc, Fin.val_last] at this
    omega
  simp only [Move.input, passiveInputProjection, coordinateSelector_apply, passiveInputIndex,
    Fin.addCases_left, affinePacketInput_ordinary, affineOrdinaryMap, Pi.add_apply, Pi.sub_apply,
    Replacement.swap_apply, Equiv.swap_apply_of_ne_of_ne ne₁ ne₂, Fin.append_left]
  ring

/-- The passive and affine inputs of the thickness change read the old
transverse coordinate from the solved last coordinate. -/
theorem thickness_transverse {n K : ℕ} (b : Space n) (u : Space 1) (ratio : ℕ → Space 1)
    (hu : Tendsto ratio atTop (𝓝 u)) (z : Space (((n + 1) + 1) + K)) :
    (Move.passive (Fin.append b (0 : Space 1)) u ratio hu).input K
      ((Move.affine (Fin.append (Fin.append b (0 : Space 1)) u)
        (Fin.append (Fin.append b u) (0 : Space 1)) (Replacement.swap n)).input K z)
        (Fin.castAdd K (Fin.last n)) = z (Fin.castAdd K (Fin.last (n + 1))) := by
  have σ₁ : Equiv.swap (Fin.last (n + 1)) (Fin.last n).castSucc (Fin.castAdd 1 (Fin.last n)) =
      Fin.last (n + 1) := Equiv.swap_apply_right _ _
  have b₁ : (Fin.append (Fin.append b (0 : Space 1)) u : Space (n + 1 + 1))
      (Fin.castAdd 1 (Fin.last n)) = 0 := by
    rw [Fin.append_left, show (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) from rfl,
      Fin.append_right]
    rfl
  have c₁ : (Fin.append (Fin.append b u) (0 : Space 1) : Space (n + 1 + 1)) (Fin.last (n + 1)) = 0 := by
    rw [show (Fin.last (n + 1) : Fin (n + 1 + 1)) = Fin.natAdd (n + 1) (0 : Fin 1) from rfl,
      Fin.append_right]
    rfl
  simp only [Move.input, passiveInputProjection, coordinateSelector_apply, passiveInputIndex,
    Fin.addCases_left, affinePacketInput_ordinary, affineOrdinaryMap, Pi.add_apply, Pi.sub_apply,
    Replacement.swap_apply, σ₁, b₁, c₁]
  ring

/-- The passive and affine inputs keep the free inputs. -/
theorem thickness_free {n K : ℕ} (b : Space n) (u : Space 1) (ratio : ℕ → Space 1)
    (hu : Tendsto ratio atTop (𝓝 u)) (z : Space (((n + 1) + 1) + K)) (i : Fin K) :
    (Move.passive (Fin.append b (0 : Space 1)) u ratio hu).input K
      ((Move.affine (Fin.append (Fin.append b (0 : Space 1)) u)
        (Fin.append (Fin.append b u) (0 : Space 1)) (Replacement.swap n)).input K z)
        (Fin.natAdd (n + 1) i) = z (Fin.natAdd ((n + 1) + 1) i) := by
  rw [Move.input_free, Move.input_free]

namespace StageHistory

variable {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- The thickness change as one history segment, with its coordinate map:
it keeps the lower and the free inputs, and the old transverse coordinate
satisfies the stored width equation on the room.
Source: `05-elimination.tex:233–262,295–308,345–352,917–926`. -/
theorem thickness_step_map (calculus : Packages.FormulaPacketClosure source)
    (v : StageWidth H.endpoint) (hv : v.Regular H.endpoint) (power : ℕ) (hp : 0 < power)
    (u : Space 1) (ratio : ℕ → Space 1) (hu : Tendsto ratio atTop (𝓝 u)) :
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
      ∀ x ∈ H'.endpoint.field.core.realDomain,
        H.endpoint.inputAt H'.endpoint S.earlier x (Fin.castAdd K (Fin.last n)) =
          H.value v.formula (H.endpoint.inputAt H'.endpoint S.earlier x) ^ power *
            x (Fin.castAdd K (Fin.last n)) := by
  -- store the width
  obtain ⟨ok₁, pos₁, stored₁, -, -, coeff₁, -⟩ := hv.store calculus
  let H₁ := H.absorb v.formula hv.admissible ok₁ pos₁ stored₁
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
  refine ⟨_, _, _, _, H₅, S, rfl, plain, changes, valid, fun x j => ?_, fun x i => ?_, fun x hx => ?_⟩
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

#print axioms Replacement.swap_apply
#print axioms thickness_lower
#print axioms thickness_transverse
#print axioms StageHistory.thickness_step_map

end StageHistory

end Hilbert16.CleanRoom
