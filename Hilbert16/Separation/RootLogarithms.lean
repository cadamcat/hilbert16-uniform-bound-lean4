import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.RateDefects
/-!
The two root determinations have the same actual background representatives
and prescribed logarithms on their overlap. The shared lifted central atlas
and the triangular equations prove exact equality, as used in §3,
lines 270–294 and 321–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- The zero prefix at an index of value zero is the root label. -/
theorem zero_prefix_eq_root {m : ℕ} (j : Fin m) (hj : j.val = 0) :
    (⟨j.castSucc, (0 : Space j.val)⟩ : PacketLabel m) = PacketLabel.root m := by
  rcases j with ⟨j, hjm⟩
  dsimp only [Fin.val_mk] at hj
  subst j
  unfold PacketLabel.root
  apply Sigma.ext (by rfl)
  apply heq_of_eq
  funext i
  exact Fin.elim0 i

/-- Root evaluations at the same input and lift have the same actual
zeroth value, by their shared central representatives. -/
theorem root_evaluations_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (atlas : PacketAtlas Tag F n b)
    {D D' : Set ℂ} {input : ℂ → ComplexSpace (n + k)} {sign sign' : Bool}
    (left : LiftedEvaluation (atlas.raw sign (PacketLabel.root m)) D input)
    (right : LiftedEvaluation (atlas.raw sign' (PacketLabel.root m)) D' input)
    (hlift : left.lift = right.lift) {z : ℂ} (hz : z ∈ D) (hz' : z ∈ D') :
    left.jet [] z = right.jet [] z := by
  obtain ⟨W, r, _, hzW, hr, hleft⟩ := left.locally_represented z hz
  obtain ⟨W', r', _, hzW', hr', hright⟩ := right.locally_represented z hz'
  obtain ⟨hx, hv⟩ := hleft z ⟨hzW, hz⟩
  obtain ⟨hx', hv'⟩ := hright z ⟨hzW', hz'⟩
  obtain ⟨s⟩ := atlas.root_coverage sign r (input z) hx
  obtain ⟨s'⟩ := atlas.root_coverage sign' r' (input z) hx'
  have htag : atlas.central.tag s.representative = atlas.central.tag s'.representative :=
    s.same_lift.trans (hr.trans (hlift.trans (hr'.symm.trans s'.same_lift.symm)))
  calc
    left.jet [] z = (atlas.raw sign (PacketLabel.root m)).value r (input z) := hv []
    _ = s.value := atlas.root_identity sign _ _ ⟨r, hx, rfl⟩ s
    _ = s'.value := atlas.central.overlap _ _ htag ⟨s.contains, s'.contains⟩
    _ = (atlas.raw sign' (PacketLabel.root m)).value r' (input z) :=
      (atlas.root_identity sign' _ _ ⟨r', hx', rfl⟩ s').symm
    _ = right.jet [] z := (hv' []).symm

/-- The triangular equations and common free inputs preserve exact
logarithm equality whenever the actual background vectors agree. -/
theorem band_logarithms_eq_of_background_eq {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P)
    {sign sign' : Bool} {j j' : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) (hz' : z ∈ (geometry.room sign' j').domain)
    (hbackground : ∀ l, (geometry.determination sign j).background z l =
      (geometry.determination sign' j').background z l) (l : Fin m) :
    (geometry.determination sign j).logarithm l z =
      (geometry.determination sign' j').logarithm l z := by
  let V := geometry.determination sign j
  let W := geometry.determination sign' j'
  have hV := geometry.domain_inside sign j hz
  have hW := geometry.domain_inside sign' j' hz'
  have h : ∀ d : ℕ, ∀ r : Fin m, m - r.val = d → V.logarithm r z = W.logarithm r z := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r hr
      by_cases hfree : r ∈ Set.range F.freeNode
      · obtain ⟨t, rfl⟩ := hfree
        exact (V.free_identity z hV t).trans (W.free_identity z hW t).symm
      · rw [V.dependency_identity z hV r hfree, W.dependency_identity z hW r hfree,
          hbackground r]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        by_cases hrs : r < s
        · have hs : m - s.val < d := by
            have := s.isLt
            change r.val < s.val at hrs
            omega
          rw [ih (m - s.val) hs s rfl]
        · simp only [F.triangular r s (le_of_not_gt hrs), Complex.ofReal_zero, zero_mul]
  exact h (m - l.val) l rfl

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The actual root backgrounds of the two signs agree wherever both root
rooms are defined, with the selected lifts retained. -/
theorem root_backgrounds_eq (E : PacketEvaluation C T) {z : ℂ}
    (hz : z ∈ (T.geometry.room true C.firstBand).domain)
    (hz' : z ∈ (T.geometry.room false C.firstBand).domain) (l : Fin m) :
    (T.geometry.determination true C.firstBand).background z l =
      (T.geometry.determination false C.firstBand).background z l := by
  have hlabel := zero_prefix_eq_root C.firstBand C.firstBand_zero
  have hleft : (E.backgroundRaw l true (PacketLabel.root m)).lift = E.lift true C.firstBand := by
    have h := E.backgroundRaw_lift l true C.firstBand (0 : Space C.firstBand.val)
    rw [hlabel] at h
    exact h
  have hright : (E.backgroundRaw l false (PacketLabel.root m)).lift = E.lift false C.firstBand := by
    have h := E.backgroundRaw_lift l false C.firstBand (0 : Space C.firstBand.val)
    rw [hlabel] at h
    exact h
  have hraw := root_evaluations_eq (C.backgroundAtlas l)
    (E.backgroundRaw l true (PacketLabel.root m))
    (E.backgroundRaw l false (PacketLabel.root m))
    (hleft.trans (E.root_lifts.trans hright.symm))
    (by simpa only [hlabel] using E.background_zero_prefix l true C.firstBand hz)
    (by simpa only [hlabel] using E.background_zero_prefix l false C.firstBand hz')
  calc
    _ = ((E.background true C.firstBand l).jet []) z :=
      (E.background_identity true C.firstBand l z hz).symm
    _ = (E.backgroundRaw l true (PacketLabel.root m)).jet [] z := by
      have h := (E.background_zero_value l true C.firstBand [] z hz).symm
      rw [hlabel] at h
      exact h
    _ = (E.backgroundRaw l false (PacketLabel.root m)).jet [] z := hraw
    _ = ((E.background false C.firstBand l).jet []) z := by
      have h := E.background_zero_value l false C.firstBand [] z hz'
      rw [hlabel] at h
      exact h
    _ = _ := E.background_identity false C.firstBand l z hz'

/-- All prescribed root logarithms agree across the lateral overlap. This
uses their exact triangular lifts, including indices preceding the coupling. -/
theorem root_logarithms_eq (E : PacketEvaluation C T) {z : ℂ}
    (hz : z ∈ (T.geometry.room true C.firstBand).domain)
    (hz' : z ∈ (T.geometry.room false C.firstBand).domain) (l : Fin m) :
    (T.geometry.determination true C.firstBand).logarithm l z =
      (T.geometry.determination false C.firstBand).logarithm l z :=
  band_logarithms_eq_of_background_eq T.geometry hz hz' (root_backgrounds_eq E hz hz') l

end Hilbert16.Separation

#print axioms Hilbert16.Separation.root_evaluations_eq
#print axioms Hilbert16.Separation.band_logarithms_eq_of_background_eq
#print axioms Hilbert16.Separation.root_backgrounds_eq
#print axioms Hilbert16.Separation.root_logarithms_eq
