import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TagValue
/-! # The first-band backgrounds of the two signs

The backgrounds of the first band are the root raws of the background atlases. The root raws of both signs agree
with the central function at every tag, so two representatives of the first-band backgrounds of the two signs with
one tag have one value wherever both are defined.
Source: `04-calculus.tex:93–122,141–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem firstLabel_eq_root {i : Fin m} (zero : i.val = 0) (π : Space i.val) :
    (⟨i.castSucc, π⟩ : PacketLabel m) = PacketLabel.root m := by
  obtain ⟨val, hlt⟩ := i
  dsimp at zero
  subst zero
  have : π = Fin.elim0 := Subsingleton.elim _ _
  rw [this]
  rfl

/-- The root raws of the two signs of an atlas have one value at one tag. -/
theorem atlasRoot_values_agree (A : PacketAtlas Tag F n b) {L L' : LiftedFunction Tag (n + k)} {sign sign' : Bool}
    (hL : L = A.raw sign (PacketLabel.root m)) (hL' : L' = A.raw sign' (PacketLabel.root m))
    {r : L.Representative} {r' : L'.Representative} (same : L.tag r = L'.tag r') {x : ComplexSpace (n + k)}
    (hx : x ∈ L.domain r) (hx' : x ∈ L'.domain r') : L.value r x = L'.value r' x := by
  subst hL hL'
  obtain ⟨s⟩ := A.root_coverage sign r x hx
  obtain ⟨s'⟩ := A.root_coverage sign' r' x hx'
  have e := A.root_identity sign _ x ⟨r, hx, rfl⟩ s
  have e' := A.root_identity sign' _ x ⟨r', hx', rfl⟩ s'
  have central : A.central.value s.representative x = A.central.value s'.representative x :=
    A.central.overlap _ _ (s.same_lift.trans (same.trans s'.same_lift.symm)) ⟨s.contains, s'.contains⟩
  exact e.trans (central.trans e'.symm)

/-- Two representatives of the first-band backgrounds of the two signs with one tag have one value. -/
theorem firstBand_background_agree (C : PacketCore Tag F n b) {j : Fin m} (zero : j.val = 0) (l : Fin m)
    {sign sign' : Bool} {r : (C.background sign j l).Representative} {r' : (C.background sign' j l).Representative}
    (same : (C.background sign j l).tag r = (C.background sign' j l).tag r') {x : ComplexSpace (n + k)}
    (hx : x ∈ (C.background sign j l).domain r) (hx' : x ∈ (C.background sign' j l).domain r') :
    (C.background sign j l).value r x = (C.background sign' j l).value r' x :=
  atlasRoot_values_agree (C.backgroundAtlas l)
    (by rw [C.background_raw_identity sign j l, firstLabel_eq_root zero])
    (by rw [C.background_raw_identity sign' j l, firstLabel_eq_root zero]) same hx hx'

/-- Near a point, the value at one tag of the first-band background of one sign is that of the other sign. -/
theorem firstBand_tagValue_eventually (C : PacketCore Tag F n b) {j : Fin m} (zero : j.val = 0) (l : Fin m)
    {sign sign' : Bool} {τ : Tag} {r' : (C.background sign' j l).Representative}
    (tagged' : (C.background sign' j l).tag r' = τ) {x : ComplexSpace (n + k)}
    (hx : x ∈ liftedTagDomain (C.background sign j l) τ) (hx' : x ∈ (C.background sign' j l).domain r') :
    liftedTagValue (C.background sign j l) τ =ᶠ[𝓝 x] (C.background sign' j l).value r' := by
  obtain ⟨r, tagged, inside⟩ := hx
  have near : (C.background sign j l).domain r ∩ (C.background sign' j l).domain r' ∈ 𝓝 x :=
    Filter.inter_mem (((C.background sign j l).domain_open r).mem_nhds inside)
      (((C.background sign' j l).domain_open r').mem_nhds hx')
  filter_upwards [near] with y hy
  rw [liftedTagValue_actual _ tagged hy.1]
  exact firstBand_background_agree C zero l (tagged.trans tagged'.symm) hy.1 hy.2

end Hilbert16.CleanRoom
