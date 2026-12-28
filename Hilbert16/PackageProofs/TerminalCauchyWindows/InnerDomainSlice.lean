import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalCauchyWindows.ClosedValue
import Hilbert16.PackageProofs.TerminalCauchyWindows.DomainRegularity
import Hilbert16.PackageProofs.TerminalCauchyWindows.DomainSlices
/-!
# The inner wedge of a terminal family

Past its left column, the domain of one finite terminal calculation is exactly the
vertical interval between the two last good contours: the root room of each side
reaches below the real axis no further than the other side's good contour.
Source: 03-separation.tex:276–277,1118–1147,1410–1427; 02-flags.tex:581–634.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
  {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G a}


/-- The domain of a terminal family is the open vertical interval between the two last
good contours, past the left column.
Source: 03-separation.tex:276–277,1118–1147,1410–1427. -/
theorem terminal_inner_domain_slice (I : TerminalIsolation G a last earlier)
    {left : ℝ} (hleft : I.left < left) (z : ℂ) :
    z ∈ terminalInnerDomain I left ↔ left < z.re ∧
      -(I.narrowing.geometry.room false p).good z.re < z.im ∧
      z.im < (I.narrowing.geometry.room true p).good z.re := by
  classical
  set N := I.narrowing.geometry with hN
  set L := left
  have hLI : I.left < L := hleft
  have hrp : (⟨0, p.pos⟩ : Fin m) ≤ p := by
    show (0 : ℕ) ≤ p.val
    exact Nat.zero_le _
  have hcsL : N.commonStart < L := terminal_commonStart_lt_left I hleft
  -- The inner side of each lateral determination, past the common start.
  have hinner : ∀ sign : Bool, (z ∈ terminalInnerRegion I sign ↔
      N.commonStart < z.re ∧ (N.room sign ⟨0, p.pos⟩).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (N.room sign p).good z.re) := by
    intro sign
    have h := (terminal_inner_slice N sign p).2.2 z
    simpa only [terminalInnerRegion, Set.mem_inter_iff, Set.mem_ofPred_eq, ← hN] using h
  -- The root room contains the real ray, so its lower edge is negative.
  have hroot : ∀ (sign : Bool) (u : ℝ), N.commonStart < u →
      (N.room sign ⟨0, p.pos⟩).lower u < 0 := by
    intro sign u hu
    have hstart : (N.room sign ⟨0, p.pos⟩).start < u := by
      rw [N.common_start]
      exact hu
    have hmem := N.root_ray (⟨0, p.pos⟩ : Fin m) rfl sign u hstart
    simpa [signedHeight, lateralSign] using hmem.2.1
  -- The root room reaches below the axis no further than the other side's good contour.
  have hfirstL : ∀ u : ℝ, N.commonStart < u →
      -(N.room true ⟨0, p.pos⟩).lower u ≤ (N.room false ⟨0, p.pos⟩).good u :=
    fun u hu => N.first_lower ⟨0, p.pos⟩ rfl true u hu
  have hfirstR : ∀ u : ℝ, N.commonStart < u →
      -(N.room false ⟨0, p.pos⟩).lower u ≤ (N.room true ⟨0, p.pos⟩).good u :=
    fun u hu => N.first_lower ⟨0, p.pos⟩ rfl false u hu
  -- The good contours increase with the band.
  have hmono : ∀ (sign : Bool) (u : ℝ), N.commonStart < u →
      (N.room sign ⟨0, p.pos⟩).good u ≤ (N.room sign p).good u := by
    intro sign u hu
    exact (terminal_inner_slice N sign p).1 ⟨0, p.pos⟩ hrp u hu
  change ((∃ sign, z ∈ terminalInnerRegion I sign) ∧ L < z.re) ↔
    L < z.re ∧ -(N.room false p).good z.re < z.im ∧ z.im < (N.room true p).good z.re
  constructor
  · rintro ⟨⟨sign, hside⟩, hLz⟩
    obtain ⟨hcs, hlow, hhigh⟩ := (hinner sign).mp hside
    refine ⟨hLz, ?_, ?_⟩
    · cases sign with
      | false =>
        have h1 : (N.room false ⟨0, p.pos⟩).lower z.re < -z.im := by
          simpa [signedHeight, lateralSign] using hlow
        have h2 : -z.im < (N.room false p).good z.re := by
          simpa [signedHeight, lateralSign] using hhigh
        linarith
      | true =>
        have h1 : (N.room true ⟨0, p.pos⟩).lower z.re < z.im := by
          simpa [signedHeight, lateralSign] using hlow
        have hf := hfirstL z.re hcs
        have hm := hmono false z.re hcs
        linarith
    · cases sign with
      | false =>
        have h1 : (N.room false ⟨0, p.pos⟩).lower z.re < -z.im := by
          simpa [signedHeight, lateralSign] using hlow
        have hf := hfirstR z.re hcs
        have hm := hmono true z.re hcs
        linarith
      | true =>
        simpa [signedHeight, lateralSign] using hhigh
  · rintro ⟨hLz, hlo, hhi⟩
    have hu : N.commonStart < z.re := lt_trans hcsL hLz
    by_cases hcase : (N.room true ⟨0, p.pos⟩).lower z.re < z.im
    · refine ⟨⟨true, (hinner true).mpr ⟨hu, ?_, ?_⟩⟩, hLz⟩
      · simpa [signedHeight, lateralSign] using hcase
      · simpa [signedHeight, lateralSign] using hhi
    · have hcase' : z.im ≤ (N.room true ⟨0, p.pos⟩).lower z.re := le_of_not_gt hcase
      have him : z.im < 0 := lt_of_le_of_lt hcase' (hroot true z.re hu)
      refine ⟨⟨false, (hinner false).mpr ⟨hu, ?_, ?_⟩⟩, hLz⟩
      · have hneg := hroot false z.re hu
        have hlt : (N.room false ⟨0, p.pos⟩).lower z.re < -z.im := by linarith
        simpa [signedHeight, lateralSign] using hlt
      · have hlt : -z.im < (N.room false p).good z.re := by linarith
        simpa [signedHeight, lateralSign] using hlt

end Hilbert16.PackageProofs.TerminalCauchyWindows
