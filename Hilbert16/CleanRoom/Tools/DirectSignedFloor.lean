import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.PermittedAlong
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RelativeNearPermittedAlong
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.ThicknessMatchedFloor
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The single signed residual at the actual regular-coordinate hits

Use the sign-selected vanishing transverse values themselves for the
numerical floor. The dimension-preserving saturation adds exactly one
independent degree, and its reference values realize the signed
coordinate on the same completed clock.
Source: `05-elimination.tex:100–117,627–635,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X W : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected minimal floor exactly realizes the signed transverse
coordinate, with its primitive receipt and original reference clock. -/
theorem direct_signed_chain_floor_with_permission (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (f : ℕ → ℝ) (lim : Tendsto f atTop (𝓝 0))
    (s : ℕ → ℕ) (hs : StrictMono s) (sign : Bool)
    (signed : ∀ a, 0 < lateralSign sign * f (s a))
    (primitive : InductionCases.CommonClockPrimitive source) :
    ∃ (δ : NumericalWidth) (R : FloorPlan X) (v : ℕ → ℕ), StrictMono v ∧
      R.OneResidual ∧ R.Realizes B δ ∧ R.Permitted B [] ∧
      (∀ a, R.extension.subsequence a = X.indexAt W B.earlier (v a)) ∧
      (∀ a, R.value a * lateralSign sign = f (v a)) ∧ Nonempty (R.ChainShape) := by
  have conv := lim.comp hs.tendsto_atTop
  have absConv : Tendsto (fun q => |f (s q)|) atTop (𝓝 0) := by
    simpa only [abs_zero,Function.comp_apply] using conv.abs
  obtain ⟨N,tail⟩ := eventually_atTop.mp (absConv.eventually (gt_mem_nhds zero_lt_one))
  let t := s ∘ fun a => a + N
  have ht : StrictMono t := hs.comp (fun _ _ hab => Nat.add_lt_add_right hab _)
  have absSign : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  let θ : NumericalWidth := {
    value := fun a => lateralSign sign * f (t a)
    positive := fun a => signed (a+N)
    small := fun a => (le_abs_self _).trans (by
      rw [abs_mul,absSign,one_mul]
      exact (tail (a+N) (Nat.le_add_left _ _)).le)
    tends_zero := by
      simpa only [mul_zero,Function.comp_apply] using tendsto_const_nhds.mul (lim.comp ht.tendsto_atTop) }
  let u := X.indexAt W B.earlier ∘ t
  have hu : StrictMono u := (Endpoint.indexAt_strictMono B.earlier).comp ht
  obtain ⟨r,pos,decay,value⟩ := width_on_clock u hu θ.value θ.positive θ.tends_zero
  let δ : NumericalWidth := {
    value := fun a => min 1 (r a)
    positive := fun a => lt_min one_pos (pos a)
    small := fun _ => min_le_left _ _
    tends_zero := by
      simpa only [min_eq_right zero_le_one] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).min decay }
  have δvalue (a : ℕ) : δ.value (u a) = θ.value a := by
    change min 1 (r (u a)) = _
    rw [value a,min_eq_right (θ.small a)]
  obtain ⟨R,q,hq,clock,realized,one,exactValue,rows,chain⟩ := selected_chain_realization B δ u hu
  let v := t ∘ q
  have hv := ht.comp hq
  have same (a : ℕ) : R.extension.subsequence a = X.indexAt W B.earlier (v a) := congrFun clock a
  refine ⟨δ,R,v,hv,one,realized,?_,same,?_,chain⟩
  · exact primitive R B [] v hv same (by simp) rows realized.1
  · intro a
    rw [exactValue,plain.2,clock]
    change δ.value (u (q a)) * lateralSign sign = f (v a)
    rw [δvalue]
    change (lateralSign sign * f (t (q a))) * lateralSign sign = f (t (q a))
    cases sign <;> simp [lateralSign]

/-- The global relative primitive test supplies the selected
clock permission. -/
theorem direct_signed_chain_floor (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (f : ℕ → ℝ) (lim : Tendsto f atTop (𝓝 0))
    (s : ℕ → ℕ) (hs : StrictMono s) (sign : Bool)
    (signed : ∀ a, 0 < lateralSign sign * f (s a))
    (library : RelativePrimitiveLibrary source) :
    ∃ (δ : NumericalWidth) (R : FloorPlan X) (v : ℕ → ℕ), StrictMono v ∧
      R.OneResidual ∧ R.Realizes B δ ∧ R.Permitted B [] ∧
      (∀ a, R.extension.subsequence a = X.indexAt W B.earlier (v a)) ∧
      (∀ a, R.value a * lateralSign sign = f (v a)) ∧ Nonempty (R.ChainShape)  := by
  apply direct_signed_chain_floor_with_permission B plain hits f lim s hs sign signed
  intro X' I' V' R B' centers v hv clock centerClock rows decay
  exact R.permitted_along_of_library B' centers v hv clock centerClock library rows decay

/-- The fixed common ordinary room suffices for the same selected
signed residual and its exact numerical chain. -/
theorem direct_signed_chain_floor_near (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (f : ℕ → ℝ) (lim : Tendsto f atTop (𝓝 0))
    (s : ℕ → ℕ) (hs : StrictMono s) (sign : Bool)
    (signed : ∀ a, 0 < lateralSign sign * f (s a))
    (library : RelativePrimitiveNearLibrary source) :
    ∃ (δ : NumericalWidth) (R : FloorPlan X) (v : ℕ → ℕ), StrictMono v ∧
      R.OneResidual ∧ R.Realizes B δ ∧ R.Permitted B [] ∧
      (∀ a, R.extension.subsequence a = X.indexAt W B.earlier (v a)) ∧
      (∀ a, R.value a * lateralSign sign = f (v a)) ∧ Nonempty (R.ChainShape)  := by
  apply direct_signed_chain_floor_with_permission B plain hits f lim s hs sign signed
  intro X' I' V' R B' centers v hv clock centerClock rows decay
  exact R.permitted_along_near_of_library B' centers v hv clock centerClock library rows decay

/-- The selected signed width with its actual primitive receipt. -/
theorem direct_signed_floor (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (f : ℕ → ℝ) (lim : Tendsto f atTop (𝓝 0))
    (s : ℕ → ℕ) (hs : StrictMono s) (sign : Bool)
    (signed : ∀ a, 0 < lateralSign sign * f (s a))
    (library : RelativePrimitiveLibrary source) :
    ∃ (δ : NumericalWidth) (R : FloorPlan X) (v : ℕ → ℕ), StrictMono v ∧
      R.OneResidual ∧ R.Realizes B δ ∧ R.Permitted B [] ∧
      (∀ a, R.extension.subsequence a = X.indexAt W B.earlier (v a)) ∧
      ∀ a, R.value a * lateralSign sign = f (v a) := by
  obtain ⟨δ,R,v,hv,one,realized,permitted,clock,exactValue,_⟩ :=
    direct_signed_chain_floor B plain hits f lim s hs sign signed library
  exact ⟨δ,R,v,hv,one,realized,permitted,clock,exactValue⟩

#print axioms direct_signed_chain_floor_with_permission
#print axioms direct_signed_chain_floor_near
#print axioms direct_signed_chain_floor

#print axioms direct_signed_floor

end Hilbert16.CleanRoom.FloorPlan
