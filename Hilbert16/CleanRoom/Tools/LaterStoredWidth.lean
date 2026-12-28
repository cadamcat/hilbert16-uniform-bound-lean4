import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticBox
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.CleanRoom.Tools.QuietPreludeWidth
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A named width on every later chart

When the unit of a regular width is a name of its chart, or is stored
directly after it, that name keeps the value of the unit at the readings on
every later chart, and the scales are read through the same maps. So the
width with that name as its unit and the same exponent is, on every later
chart, a regular width with a moderate unit which is exactly the old width at
the readings.
Source: `05-elimination.tex:48–58,598–605,653–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem regime_at_eq' {U I E : Endpoint source} (eq : U = I) (hU : U.Earlier E)
    (h : I.Earlier E) {x : ℕ → Space (E.n + E.k)}
    (r : RegimeAt U.field.core (U.inputAt E hU ∘ x)) : RegimeAt I.field.core (I.inputAt E h ∘ x) := by
  subst eq
  exact r

private theorem strict_cast {m' m₀ : ℕ} (e : m' = m₀) (γ : Space m₀)
    (h : 0 < exponentOfCoordinates m₀ γ) :
    0 < exponentOfCoordinates m' (fun i => γ (Fin.cast e i)) := by
  subst e
  simpa using h

private theorem sum_cast {m' m₀ : ℕ} (e : m' = m₀) (γ : Space m₀) (s' : Fin m' → ℝ) (s : Fin m₀ → ℝ)
    (hs : ∀ i, s (Fin.cast e i) = s' i) :
    (∑ i, γ (Fin.cast e i) * s' i) = ∑ i, γ i * s i := by
  subst e
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hs i]
  rfl

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A slot of a later chart which has, at the readings, the value of the unit
of a regular width gives there a regular width with a moderate unit and the
same exponent which is exactly the old width at the readings. -/
theorem Earlier.slot_unit_width {U K : Endpoint source} (w : StageWidth U) (regular : w.Regular U)
    (ok : (U.history.packet w.unit).isSome) (hK : U.Earlier K) (j : Fin (K.d+1))
    (value : ∀ x ∈ K.field.core.realDomain,
      (K.slots j).value x = U.history.value w.unit (U.inputAt K hK x)) :
    ∃ u : StageWidth K, u.unit = .base j ∧ u.Regular K ∧ u.moderateUnit K ∧
      (∃ hm : K.m = U.m, ∀ i, u.exponent i = w.exponent (Fin.cast hm i)) ∧
      EqOn (u.current K) (w.current U ∘ U.inputAt K hK) K.field.core.realDomain := by
  -- the scales
  obtain ⟨hm,scales⟩ := hK.current
  let u : StageWidth K := ⟨fun i => w.exponent (Fin.cast hm i),strict_cast hm w.exponent w.strict,.base j⟩
  have current : EqOn (u.current K) (w.current U ∘ U.inputAt K hK) K.field.core.realDomain := by
    intro x hx
    rw [Function.comp_apply,Width.current_product,Width.current_product]
    change (K.slots j).value x * K.field.monomial (exponentOfCoordinates K.m u.exponent) x =
      U.history.value w.unit (U.inputAt K hK x) *
        U.field.monomial (exponentOfCoordinates U.m w.exponent) (U.inputAt K hK x)
    rw [value x hx]
    congr 1
    simp only [RealPacketField.monomial,exponentCoordinates_ofCoordinates]
    congr 2
    exact sum_cast hm w.exponent (fun i => K.field.scale x i) (fun i => U.field.scale (U.inputAt K hK x) i)
      (fun i => scales x hx i)
  -- the limit of the unit along every regime of the old chart
  obtain ⟨_,bounded,c,hc,lim⟩ := regular
  have former (W : PacketRegimeWitness U.field.core) :
      Tendsto (U.history.value w.unit ∘ W.point) atTop (𝓝 c) := by
    have conv := U.history.tendsto_on_regime w.unit ok bounded U.anchors true
    have same := tendsto_nhds_unique conv (Complex.continuous_ofReal.continuousAt.tendsto.comp lim)
    have all := U.history.tendsto_on_regime w.unit ok bounded W true
    rw [same] at all
    exact Complex.continuous_re.continuousAt.tendsto.comp all
  -- the readings of the later anchors are a regime of the old chart along a selection
  obtain ⟨t,ht,regimes⟩ := common_pullback_regimes K K.anchors
  have le : U.path.length ≤ K.path.length := by
    have read := congrArg List.length hK.instructions_eq
    simp only [List.length_take, Endpoint.instructions, List.length_map] at read
    omega
  obtain ⟨W,hW⟩ := regime_at_eq' hK.atStep_length (K.atStep_earlier _) hK (regimes _ le)
  have subLim : Tendsto (fun q => (K.slots j).value (K.anchors.point (t q))) atTop (𝓝 c) := by
    have moved := former W
    rw [hW] at moved
    exact moved.congr fun q => (value _ (K.anchors.admissible (t q))).symm
  have newOk : (K.history.packet u.unit).isSome := rfl
  have newBound := (K.history.packet_result u.unit (Option.some_get newOk).symm).boundedNear_of_positive
    (K.history.positive j)
  have conv := K.history.tendsto_on_regime u.unit newOk newBound K.anchors true
  have same := tendsto_nhds_unique (conv.comp ht.tendsto_atTop)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp subLim)
  rw [same] at conv
  have limit : Tendsto (K.history.value u.unit ∘ K.anchors.point) atTop (𝓝 c) :=
    Complex.continuous_re.continuousAt.tendsto.comp conv
  exact ⟨u,rfl,⟨trivial,newBound,c,hc,limit⟩,K.named_width_moderate u j rfl,⟨hm,fun _ => rfl⟩,current⟩

/-- The unit of a regular width stored directly after a chart gives, on every
later chart, a regular width with a moderate unit and the same exponent which
is exactly the old width at the readings. -/
theorem Earlier.stored_unit_width {U H K : Endpoint source} (w : StageWidth U) (regular : w.Regular U)
    (ok : (U.history.packet w.unit).isSome) (hU : U.Earlier H)
    (ins : H.instructions = U.instructions ++ [.absorb w.unit]) (hd : U.d + 1 ≤ H.d)
    (h : H.Earlier K) :
    ∃ u : StageWidth K, (∃ j, u.unit = .base j) ∧ u.Regular K ∧ u.moderateUnit K ∧
      (∃ hm : K.m = U.m, ∀ i, u.exponent i = w.exponent (Fin.cast hm i)) ∧
      EqOn (u.current K) (w.current U ∘ U.inputAt K (hU.trans h)) K.field.core.realDomain := by
  have hK : U.Earlier K := hU.trans h
  -- the stored name
  have stored : K.instructions[U.instructions.length]? = some (.absorb w.unit) := by
    have lenH : H.path.length = U.instructions.length + 1 := by
      have e := congrArg List.length ins
      simpa [Endpoint.instructions] using e
    have e := congrArg (fun l : List Instruction => l[U.instructions.length]?) h.instructions_eq
    rw [List.getElem?_take_of_lt (by omega), ins] at e
    simpa using e
  have dK : U.d + 1 ≤ K.d := hd.trans h.d_le
  let j : Fin (K.d+1) := ⟨U.d+1,by omega⟩
  obtain ⟨u,named,rest⟩ := hK.slot_unit_width w regular ok j fun x hx =>
    hK.stored w.unit stored j rfl x hx
  exact ⟨u,⟨j,named⟩,rest⟩

/-- A regular width whose unit is a name of its chart gives, on every later
chart, a regular width with a moderate unit and the same exponent which is
exactly the old width at the readings. -/
theorem Earlier.named_unit_width {U K : Endpoint source} (w : StageWidth U) (regular : w.Regular U)
    {i : Fin (U.d+1)} (named : w.unit = .base i) (hK : U.Earlier K) :
    ∃ u : StageWidth K, (∃ j, u.unit = .base j) ∧ u.Regular K ∧ u.moderateUnit K ∧
      (∃ hm : K.m = U.m, ∀ i, u.exponent i = w.exponent (Fin.cast hm i)) ∧
      EqOn (u.current K) (w.current U ∘ U.inputAt K hK) K.field.core.realDomain := by
  have dK : U.d ≤ K.d := hK.d_le
  let j : Fin (K.d+1) := ⟨i.val,by omega⟩
  have ok : (U.history.packet w.unit).isSome := by
    rw [named]
    rfl
  obtain ⟨u,hu,rest⟩ := hK.slot_unit_width w regular ok j fun x hx => by
    rw [hK.slot i j rfl x hx, named]
    rfl
  exact ⟨u,⟨j,hu⟩,rest⟩

#print axioms Earlier.slot_unit_width
#print axioms Earlier.stored_unit_width
#print axioms Earlier.named_unit_width

end Hilbert16.CleanRoom.Endpoint
