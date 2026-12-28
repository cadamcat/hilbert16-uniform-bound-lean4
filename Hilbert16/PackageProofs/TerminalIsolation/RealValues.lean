import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.PieceTransport
/-!
# Retained coupled values on the real ray

The real ray is in the first band's interior on both states. The same
path and lifts identify the actual first-band piece values independently
of the later choices of seams.
Source: 03-separation.tex:104–112,1104–1111.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- A real point of the first-band room in the window is admitted, below the top of the
first-band collar. -/
private theorem firstBand_real_admitted {R' : PacketRequest m n k b} (T : PacketTest F n b R')
    (H : RateThreshold m) (sign : Bool) {u : ℝ}
    (hroom : (u : ℂ) ∈ (T.geometry.room sign C.firstBand).domain)
    (hwin : T.InWindow H (u : ℂ).re) :
    (u : ℂ) ∈ T.admittedRegion H sign C.firstBand .band ∧
      signedHeight sign (u : ℂ) < (T.geometry.room sign C.firstBand).good (u : ℂ).re +
        (T.geometry.room sign C.firstBand).collarWidth (u : ℂ).re := by
  have hstart := hroom.1
  have hsh : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
  have ho := (T.geometry.room sign C.firstBand).ordered (u : ℂ).re hstart
  have hsmall := (T.geometry.room sign C.firstBand).collar_small (u : ℂ).re hstart
  have hc := (T.geometry.room sign C.firstBand).collar_positive (u : ℂ).re hstart
  have hs := (T.geometry.room sign C.firstBand).side_positive (u : ℂ).re hstart
  exact ⟨⟨⟨hroom, hsh.le.trans (by linarith [ho.2.1, hsmall.1])⟩, hwin⟩,
    lt_of_eq_of_lt hsh (by linarith [hsmall.1])⟩

/-- The selected old member takes its values from the controlled family.
Use that family's common threshold on the original side of the real identity.
Source: 03-separation.tex:91–112,1104–1111,1335–1374. -/
theorem coupled_real_value_eq_from_family {p : Fin m} {ell : Space m}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (G : CoupledFamily A E p ell) (i : ι)
    (next : SelectedCoupledPrefix V p ell)
    (hpath : SamePacketPath (A.test i) next.test)
    (hlifts : (next.evaluation ()).lift = (E i).lift) :
    ∀ sign (u : ℝ), (u : ℂ) ∈ coupledDomain (A.test i).geometry sign p →
      (u : ℂ) ∈ coupledDomain next.test.geometry sign p →
      (A.test i).InWindow G.bounds.threshold u →
      next.test.InWindow next.coupled.bounds.threshold u →
      (next.coupled.packet () sign).value u = (G.packet i sign).value u := by
  intro sign u hG hnext hwinG hwinNext
  have hstartG : (A.test i).geometry.commonStart < u := by
    rcases hG with ⟨j, _, hroom, _⟩
    have hroomStart : ((A.test i).geometry.room sign j).start < u := by
      simpa using hroom.1
    simpa only [(A.test i).geometry.common_start] using hroomStart
  have hstartNext : next.test.geometry.commonStart < u := by
    rcases hnext with ⟨j, _, hroom, _⟩
    have hroomStart : (next.test.geometry.room sign j).start < u := by
      simpa using hroom.1
    simpa only [next.test.geometry.common_start] using hroomStart
  have hpfirst : C.firstBand ≤ p := by
    change C.firstBand.val ≤ p.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  have hfirstStartG : ((A.test i).geometry.room sign C.firstBand).start < u := by
    rw [(A.test i).geometry.common_start]
    exact hstartG
  have hfirstStartNext : (next.test.geometry.room sign C.firstBand).start < u := by
    rw [next.test.geometry.common_start]
    exact hstartNext
  have hroomG := (A.test i).geometry.root_ray C.firstBand C.firstBand_zero sign u hfirstStartG
  have hroomNext := next.test.geometry.root_ray C.firstBand C.firstBand_zero sign u hfirstStartNext
  have hpositiveG : 0 < ((A.test i).geometry.room sign C.firstBand).good u -
      ((A.test i).geometry.room sign C.firstBand).collarWidth u := by
    rcases ((A.test i).geometry.room sign C.firstBand).collar_small u hfirstStartG with
      ⟨hgood, hwidth⟩
    nlinarith
  have hpositiveNext : 0 < (next.test.geometry.room sign C.firstBand).good u -
      (next.test.geometry.room sign C.firstBand).collarWidth u := by
    rcases (next.test.geometry.room sign C.firstBand).collar_small u hfirstStartNext with
      ⟨hgood, hwidth⟩
    nlinarith
  have hinteriorG : (u : ℂ) ∈ coupledInterior (A.test i).geometry sign C.firstBand p := by
    simp only [coupledInterior, Set.mem_setOf_eq]
    refine ⟨hroomG, ?_⟩
    constructor
    · intro h
      rw [C.firstBand_zero] at h
      omega
    · intro _
      simpa [signedHeight] using hpositiveG
  have hinteriorNext : (u : ℂ) ∈ coupledInterior next.test.geometry sign C.firstBand p := by
    simp only [coupledInterior, Set.mem_setOf_eq]
    refine ⟨hroomNext, ?_⟩
    constructor
    · intro h
      rw [C.firstBand_zero] at h
      omega
    · intro _
      simpa [signedHeight] using hpositiveNext
  obtain ⟨hadmG, htopG⟩ :=
    firstBand_real_admitted (A.test i) G.bounds.threshold sign hroomG hwinG
  obtain ⟨hadmN, htopN⟩ :=
    firstBand_real_admitted next.test next.coupled.bounds.threshold sign hroomNext hwinNext
  have hpiece := samePath_piece_jet_eq hpath hlifts sign C.firstBand p ell
    ((G.packet i sign).piece C.firstBand hpfirst)
    ((next.coupled.packet () sign).piece C.firstBand hpfirst)
    ⟨hroomG, (G.packet i sign).piece_domain C.firstBand hpfirst u hadmG (fun _ => htopG)⟩
    ⟨hroomNext, (next.coupled.packet () sign).piece_domain C.firstBand hpfirst u hadmN
      (fun _ => htopN)⟩
  calc
    (next.coupled.packet () sign).value u =
        ((next.coupled.packet () sign).piece C.firstBand hpfirst).jet [] u :=
      (next.coupled.packet () sign).interior_identity C.firstBand hpfirst u hinteriorNext hnext
        hwinNext
    _ = ((G.packet i sign).piece C.firstBand hpfirst).jet [] u := hpiece.symm
    _ = (G.packet i sign).value u :=
      (G.packet i sign).interior_identity C.firstBand hpfirst u hinteriorG hG hwinG
        |>.symm


theorem coupled_real_value_eq {p : Fin m} {ell : Space m}
    (G next : SelectedCoupledPrefix V p ell)
    (hpath : SamePacketPath G.test next.test)
    (hlifts : (next.evaluation ()).lift = (G.evaluation ()).lift) :
    ∀ sign (u : ℝ), (u : ℂ) ∈ coupledDomain G.test.geometry sign p →
      (u : ℂ) ∈ coupledDomain next.test.geometry sign p →
      G.test.InWindow G.coupled.bounds.threshold u →
      next.test.InWindow next.coupled.bounds.threshold u →
      (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u :=
  coupled_real_value_eq_from_family G.coupled () next hpath hlifts

end Hilbert16.PackageProofs.TerminalIsolation
