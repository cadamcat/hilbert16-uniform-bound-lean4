import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawRoomsAtColumns
import Hilbert16.RequestRooms.AngularRooms
/-! # The rooms of a member inside those of a wider test at a far column

A member of a family in the angular rooms, with buffers above eight and backgrounds controlled to order ten, lies at far
columns in the rooms of every wider test on its path whose backgrounds have the same real jets there to order ten and are
controlled to order ten as well. Beyond one common threshold, every point of a room of the member at such a column is in
the room of the test with the same sign and band.
Source: `02-flags.tex:352–364,581–634,659–697,735–774`; `03-separation.tex:91–112,191–205`; `04-calculus.tex:795–812`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

private theorem atHeight_signed (sign : Bool) (z : ℂ) : atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [atHeight, signedHeight, lateralSign]

private theorem atHeight_form (sign : Bool) (u v : ℝ) :
    atHeight sign u v = (u : ℂ) + Complex.I * ((lateralSign sign * v : ℝ) : ℂ) := by
  simp [atHeight]

private theorem abs_lateral (sign : Bool) (v : ℝ) : |lateralSign sign * v| = |v| := by
  cases sign <;> simp [lateralSign]

/-- Beyond one common threshold of a family in the angular rooms, with buffers above eight and backgrounds controlled to
order ten, each point of a room of a member lies in the room of the same sign and band of every wider test at its column,
when the backgrounds of the test are controlled to order ten with the same constant and have the same real jets there.
Source: `02-flags.tex:352–364,581–634,659–697,735–774`; `03-separation.tex:91–112,191–205`; `04-calculus.tex:795–812`. -/
theorem controlledFamily_bandsAt (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    (buffers : ∀ i, 9 ≤ (A.test i).geometry.bufferPower) (order : 10 ≤ R.taylorOrder) {N : ℕ} (orderN : 10 ≤ N)
    {c e : ℝ} (hc : 0 < c) (bound : A.commonBound ≤ c) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (z : ℂ), (A.test i).workingAnchor - R.backstep ≤ z.re →
      (A.test i).geometry.commonStart < z.re → H.Ready (A.test i).path z.re →
      ∀ {W : PacketRequest m n k b} (T : PacketTest F n b W) (control : Bool → Fin m → Fin m → ControlledBackground N),
        (∀ sign j l, (T.geometry.room sign j).domain ∩ {w | T.workingAnchor - W.backstep ≤ w.re} ⊆
          (control sign j l).domain) →
        (∀ sign j l, EqOn (control sign j l).value (fun w => (T.geometry.determination sign j).background w l)
          (T.geometry.room sign j).domain) →
        (∀ sign j l u, (control sign j l).reference u = (T.path.referenceBackground u l : ℂ)) →
        (∀ sign j l, (control sign j l).constant ≤ c) → T.workingAnchor - W.backstep ≤ z.re →
        WiderGeometryAt (A.test i) T.geometry z.re c e 8 →
        (∀ a ≤ 10, ∀ l, realJet a (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re =
          realJet a (fun t => (T.path.referenceBackground t l : ℂ)) z.re) →
        ∀ sign j, z ∈ ((A.test i).geometry.room sign j).domain → z ∈ (T.geometry.room sign j).domain := by
  obtain ⟨H, common, rooms⟩ := controlledFamily_roomsInWider A angular (B := 8) (fun i => buffers i)
    (L := ((N : ℝ) + R.taylorOrder + 2) * c) (by positivity) hc (e := e)
  refine ⟨H, common, fun i z cut started ready W T control domain value reference constant cutT wider jets sign j here => ?_⟩
  have inWider := rooms i z.re started ready T.geometry wider sign (fun j l v _ unit inA inT => ?_) j
    (signedHeight sign z) (by rw [atHeight_signed]; exact here)
  · rwa [atHeight_signed] at inWider
  · have point := atHeight_form sign z.re v
    have reT : (atHeight sign z.re v).re = z.re := by simp [atHeight]
    have inB : (atHeight sign z.re v) ∈ (control sign j l).domain :=
      domain sign j l ⟨inT, by change _ ≤ (atHeight sign z.re v).re; rw [reT]; exact cutT⟩
    have inD : (atHeight sign z.re v) ∈ (A.backgroundControl i sign j l).domain :=
      A.background_domain i sign j l ⟨inA, by change _ ≤ (atHeight sign z.re v).re; rw [reT]; exact cut⟩
    have vT : (control sign j l).value (atHeight sign z.re v) =
        (T.geometry.determination sign j).background (atHeight sign z.re v) l := value sign j l inT
    have vA : (A.backgroundControl i sign j l).value (atHeight sign z.re v) =
        ((A.test i).geometry.determination sign j).background (atHeight sign z.re v) l := A.background_value i sign j l inA
    rw [← vT, ← vA]
    rw [point] at inB inD ⊢
    have close := controlledBackgrounds_close (control sign j l) (A.backgroundControl i sign j l) (order := 10) orderN order
      (by rw [abs_lateral]; exact unit) inB inD (fun a low => by
        have h := jets a low l
        have refT : (control sign j l).reference = fun t => (T.path.referenceBackground t l : ℂ) :=
          funext (reference sign j l)
        have refA : (A.backgroundControl i sign j l).reference = fun t => ((A.test i).path.referenceBackground t l : ℂ) :=
          funext (A.background_reference i sign j l)
        rw [refT, refA]
        exact h.symm) (constant sign j l) ((A.background_bound i sign j l).trans bound)
    rw [abs_lateral] at close
    exact close

#print axioms controlledFamily_bandsAt

end Hilbert16.CleanRoom.JointGrowth
