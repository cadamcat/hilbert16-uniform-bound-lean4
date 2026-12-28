import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Room growth of tests with the same path, ordinary value and determinations on smaller rooms -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private lemma bandDetermination_scale_eq {P P' : FreePath F} (hp : P' = P)
    {D' : Bool → Fin m → BandDetermination P'} {D : Bool → Fin m → BandDetermination P}
    (hD : HEq D' D) (sign : Bool) (j : Fin m) (z : ℂ) :
    (D' sign j).scale j z = (D sign j).scale j z := by
  subst hp
  cases hD
  rfl

/-- Room growth passes to smaller rooms on the same paths and ordinary value
where the own-band scale agrees pointwise. The new cut is later and
readiness implies readiness for the original growth estimate.
Source: 04-calculus.tex:46–62. -/
theorem OrdinaryRoomGrowth.of_sub_rooms_at_same_scale {R R' : PacketRequest m n k b} {ι : Type}
    {test : ι → PacketTest F n b R} {threshold : RateThreshold m}
    (h : OrdinaryRoomGrowth test threshold) (test' : ι → PacketTest F n b R')
    (hpath : ∀ i, (test' i).path = (test i).path)
    (hvalue : ∀ i, (test' i).ordinary.value = (test i).ordinary.value)
    (hroom : ∀ i sign (j : Fin m) z, z ∈ ((test' i).geometry.room sign j).domain →
      z ∈ ((test i).geometry.room sign j).domain)
    (scale : ∀ i sign (j : Fin m) z, z ∈ ((test' i).geometry.room sign j).domain →
      ((test' i).geometry.determination sign j).scale j z = ((test i).geometry.determination sign j).scale j z)
    (threshold' : RateThreshold m)
    (hready : ∀ i u, threshold'.Ready (test i).path u → threshold.Ready (test i).path u)
    (hcut : ∀ i, (test i).workingAnchor - R.backstep ≤ (test' i).workingAnchor - R'.backstep) :
    OrdinaryRoomGrowth test' threshold' := by
  rcases h with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro i sign j z hz' hf hready'
  have hz : z ∈ ((test i).geometry.room sign j).domain := hroom i sign j z hz'
  have hready'' : threshold'.Ready (test i).path z.re := by
    rw [← hpath i]
    exact hready'
  have hready_old : threshold.Ready (test i).path z.re := hready i z.re hready''
  have hscale :
      (((test' i).geometry.determination sign j).scale j z).re =
        (((test i).geometry.determination sign j).scale j z).re :=
    congrArg Complex.re (scale i sign j z hz')
  have henter : (test' i).path.enteringExceptional j = (test i).path.enteringExceptional j :=
    congrArg (fun P => P.enteringExceptional j) (hpath i)
  calc
    Real.log (max 1 ‖deriv (test' i).ordinary.value z‖) =
        Real.log (max 1 ‖deriv (test i).ordinary.value z‖) := by rw [hvalue i]
    _ ≤ K * ((((test i).geometry.determination sign j).scale j z).re +
          (test i).path.enteringExceptional j) := hK i sign j z hz ((hcut i).trans hf) hready_old
    _ = K * ((((test' i).geometry.determination sign j).scale j z).re +
          (test' i).path.enteringExceptional j) := by rw [← hscale, ← henter]

/-- Room growth passes to tests on the same paths, with the same ordinary values and the same band
determinations, whose rooms lie in the old rooms, past a threshold whose readiness gives the old
one's, with each cut at or after the old one. This serves restrictions of a family to later angular starts or to narrower rooms.
Source: 04-calculus.tex:46–62. -/
theorem OrdinaryRoomGrowth.of_sub_rooms {R R' : PacketRequest m n k b} {ι : Type}
    {test : ι → PacketTest F n b R} {threshold : RateThreshold m}
    (h : OrdinaryRoomGrowth test threshold) (test' : ι → PacketTest F n b R')
    (hpath : ∀ i, (test' i).path = (test i).path)
    (hvalue : ∀ i, (test' i).ordinary.value = (test i).ordinary.value)
    (hdet : ∀ i, HEq (test' i).geometry.determination (test i).geometry.determination)
    (hroom : ∀ i sign (j : Fin m) z, z ∈ ((test' i).geometry.room sign j).domain →
      z ∈ ((test i).geometry.room sign j).domain)
    (threshold' : RateThreshold m)
    (hready : ∀ i u, threshold'.Ready (test i).path u → threshold.Ready (test i).path u)
    (hcut : ∀ i, (test i).workingAnchor - R.backstep ≤ (test' i).workingAnchor - R'.backstep) :
    OrdinaryRoomGrowth test' threshold' :=
  h.of_sub_rooms_at_same_scale test' hpath hvalue hroom
    (fun i sign j z _ => bandDetermination_scale_eq (hpath i) (hdet i) sign j z)
    threshold' hready hcut

end Hilbert16.Blueprint
