import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PersistentNames
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.CompletedFloorScales
import Hilbert16.CleanRoom.Tools.FormulaCoordinateRead
import Hilbert16.CleanRoom.Tools.FormulaThroughCharges
import Hilbert16.CleanRoom.Tools.LocalWidthTransport
import Hilbert16.CleanRoom.Tools.RegularInverseReadings
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.PrefixSupport
/-! # Collected divisor powers of the transported width

Scalar names persist through the completed ordinary block. The
coordinate readings and inverse differential columns add only
nonnegative-order exponents to collected products. The original
unit's power bounds on the selected retained clock therefore pay
its transported unit as well. Source: `05-elimination.tex:264–281,452–474,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

/-- A direct scalar or ordinary reading introduces only named
monomials of nonnegative order. -/
theorem exposed_reading_nonnegative (U : Endpoint source) (f : U.Expression)
    (form : (∃ i : Fin (U.d+1), f = .base i) ∨ (∃ i : Fin U.n, f = .ordinary i)) :
    ∀ γ ∈ (f.exposed U.instructions).exponents, 0 ≤ exponentOfCoordinates U.m γ := by
  rcases form with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · unfold PacketFormula.exposed
    simp only [PacketFormula.expose]
    split
    · rename_i γ named
      have pos := U.named_order i γ named
      simp [PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,pos]
    · simp [PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,exponentOfCoordinates_zero]
  · simp [PacketFormula.exposed,PacketFormula.expose,PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,exponentOfCoordinates_zero]

end Endpoint

namespace StageHistory

variable {Tag Tag' : Type} {M N N' K K' D D' : ℕ}
  {G : FlagSignature M K} {G' : FlagSignature M K'} {c : Space N} {c' : Space N'}
  {Y : Fin (D+1) → RealPacketField Tag G N c} {Z : Fin (D'+1) → RealPacketField Tag' G' N' c'}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}
  (H : StageHistory source Y B) (H' : StageHistory source Z B') (h : H.endpoint.Earlier H'.endpoint)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every originally collected upper exponent retains a power
bound in the ambient matched realized width. -/
theorem transported_width_moderate (base : Fin (D+1) → PacketFormula (D'+1) N' M K')
    (ord : Fin N → PacketFormula (D'+1) N' M K')
    (inv : Fin (N+K) → Fin (N'+K') → PacketFormula (D'+1) N' M K')
    (baseForm : ∀ i, ∃ j : Fin (D'+1), j.val = i.val ∧ base i = .base j)
    (ordForm : ∀ j, (∃ i : Fin (D'+1), ord j = .base i) ∨ (∃ i : Fin N', ord j = .ordinary i))
    (invPos : ∀ i j γ, γ ∈ ((inv i j).exposed H'.endpoint.instructions).exponents → 0 ≤ exponentOfCoordinates M γ)
    (w : StageWidth H.endpoint) (paid : w.moderateUnit H.endpoint)
    (kept : H.endpoint.AnchorsKept H'.endpoint h)
    (v : StageWidth H'.endpoint) (new : v.Regular H'.endpoint)
    (unitEq : v.unit = PacketFormula.through base ord inv w.unit)
    (width : ∀ᶠ a in atTop, v.current H'.endpoint (B'.point a) =
      w.current H.endpoint (H.endpoint.inputAt H'.endpoint h (B'.point a))) :
    v.moderateUnit H'.endpoint := by
  let J := H.endpoint
  let U := H'.endpoint
  let ρ := v.current U ∘ B'.point
  let scales := U.field.scale ∘ B'.point
  let old := w.current J ∘ B.point
  let oldScale := J.field.scale ∘ B.point
  have actualScale (a : ℕ) : scales a = J.field.scale (J.inputAt U h (B'.point a)) := by
    obtain ⟨eq,read⟩ := h.current
    funext j
    have readj := read _ (B'.admissible a) j
    change (Y 0).scale (J.inputAt U h (B'.point a)) (Fin.cast eq j) = (Z 0).scale (B'.point a) j at readj
    have cast : Fin.cast eq j = j := by cases eq; rfl
    rw [cast] at readj
    exact readj.symm
  have oldRead (a : ℕ) (j : Fin M) : oldScale a j = B.flag.scale a (Fin.cast rfl j) := by
    exact (J.flag_scale_eq_field a j).symm
  have newRead (a : ℕ) (j : Fin M) : scales a j = B'.flag.scale a (Fin.cast rfl j) := by
    exact (U.flag_scale_eq_field a j).symm
  obtain ⟨pos,lim⟩ := new.vanishes
  have unit := pos.and (lim.eventually (gt_mem_nhds zero_lt_one) |>.mono fun _ hv => hv.le)
  have oldUpper := PacketFormula.moderateDivisors.exponent_upper B.flag rfl oldRead w.unit J.instructions paid
  have upper (γ : Space M) (mem : γ ∈ (w.unit.exposed J.instructions).exponents) : Factors.upper γ scales ρ := by
    obtain ⟨N,power⟩ := oldUpper γ mem
    refine ⟨N,?_⟩
    filter_upwards [(Endpoint.indexAt_strictMono h).tendsto_atTop.eventually power,kept,width] with a ha hk hw
    change ρ a ^ N ≤ Factors.exponential (-γ) (scales a)
    have r : ρ a = old (J.indexAt U h a) := hw.trans (congrArg (w.current J) hk)
    have s : scales a = oldScale (J.indexAt U h a) := (actualScale a).trans (congrArg J.field.scale hk)
    rw [r,s]
    exact ha
  have names (i : Fin (D+1)) (γ : Space M) (named : Factors.named M J.instructions i.val = some γ) :
      (base i).expose (Factors.named M U.instructions) = .monomial γ := by
    obtain ⟨j,idx,eq⟩ := baseForm i
    rw [eq,PacketFormula.expose,idx,h.named_at M i.val (Nat.le_of_lt_succ i.isLt : i.val ≤ J.d),named]
  have basePos (i : Fin (D+1)) : ∀ γ ∈ ((base i).exposed U.instructions).exponents, 0 ≤ exponentOfCoordinates M γ := by
    obtain ⟨j,_,eq⟩ := baseForm i
    exact U.exposed_reading_nonnegative _ (Or.inl ⟨j,eq⟩)
  have ordPos (i : Fin N) := U.exposed_reading_nonnegative (ord i) (ordForm i)
  have powers := PacketFormula.through_exponent_upper B'.flag rfl newRead (unit.mono fun _ hv => hv.1.le)
    (fun i => (base i).exposed U.instructions) (fun i => (ord i).exposed U.instructions)
    (fun i j => (inv i j).exposed U.instructions) basePos ordPos invPos
    (w.unit.exposed J.instructions) upper
  intro γ mem negative
  change γ ∈ (PacketFormula.expose (Factors.named M U.instructions) (v.unit : PacketFormula (D'+1) N' M K')).exponents at mem
  rw [unitEq] at mem
  have expose := PacketFormula.expose_through (Factors.named M J.instructions) (Factors.named M U.instructions) base ord inv names (w.unit : PacketFormula (D+1) N M K)
  change γ ∈ ((PacketFormula.through base ord inv (w.unit : PacketFormula (D+1) N M K)).expose (Factors.named M U.instructions)).exponents at mem
  rw [expose] at mem
  exact ((powers γ mem).inverted B'.flag rfl newRead unit negative).neg

#print axioms transported_width_moderate

end StageHistory
end Hilbert16.CleanRoom
