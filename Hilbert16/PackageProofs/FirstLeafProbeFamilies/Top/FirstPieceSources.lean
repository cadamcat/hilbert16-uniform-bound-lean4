import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CentralAnalytic
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.OuterPieceDefect
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SourceBand
import Hilbert16.RootTargets.RootPacket
/-!
# Actual finite sources for the first coupled child pieces

The central piece is holomorphic and has no sources. The next piece is
its original raw child, with no remaining normalization. Its original
finite supported sources therefore retain their full common precision,
prefactor and count on the admitted band.
Source: 03-separation.tex:174–205,270–294,1065–1116,1335–1365.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The actual first-step pieces have a common finite source budget on
their admitted bands. The inner piece has exactly zero sources. -/
theorem probe_first_step_piece_sources (B : DifferentiatedPacketBounds A E)
    (p : Fin m) (hp : p.val = 1) (ell : Space m)
    (raw : ∀ sign j, j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (hzero : [] ∈ R.derivatives) (i : ι) (sign : Bool) (j : Fin m) (hj : j ≤ p)
    (V : FormulaEvaluation (E i) (coupledFormula sign j p ell)
      (((A.test i).geometry.room sign j).domain ∩
        (E i).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    ∃ (count : ℕ) (source : Fin count → PacketSource (E i) sign j B.threshold),
      count ≤ B.sourceCount ∧ (j.val = 0 → count = 0) ∧
      (∀ q, Function.support (source q).value ⊆ ((A.test i).geometry.room sign j).domain) ∧
      (∀ z ∈ (A.test i).admittedRegion B.threshold sign j .band,
        fderiv ℝ (V.jet []) z Complex.I - Complex.I * fderiv ℝ (V.jet []) z 1 =
          ∑ q, (source q).value z) ∧
      ∀ q, B.sourcePrecision ≤ (source q).precision ∧
        (source q).prefactor ≤ B.constant ∧ B.sourcePrecision ≤ (source q).costLower := by
  classical
  have hdom (z : ℂ) (hz : z ∈ (A.test i).admittedRegion B.threshold sign j .band) :
      z ∈ ((A.test i).geometry.room sign j).domain ∩
        (E i).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ :=
    ⟨hz.1.1, (B.coverage i z hz.2).1 sign _
      (Or.inl ⟨j, _, rfl, raw sign j hj, hz.1⟩)⟩
  by_cases houter : j = p
  · subst j
    let S := B.sources i sign p (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩)
      (Or.inl ⟨prefixCoefficients ell p, rfl, Or.inl (raw sign p le_rfl)⟩) [] hzero .path
    refine ⟨S.count, fun q => probeSourceOnBand (S.source q),
      B.source_count i sign p _ _ [] hzero .path, S.root_count,
      fun q => probeSourceOnBand_support (S.source q), ?_, ?_⟩
    · intro z hz
      rw [probe_outer_piece_defect (E i) sign p ell V z (hdom z hz)]
      have hsum : (∑ q, (probeSourceOnBand (S.source q)).value z) =
          ∑ q, (S.source q).value z := by
        apply Finset.sum_congr rfl
        intro q _
        simp only [probeSourceOnBand, if_pos (hdom z hz).1]
      rw [hsum]
      exact S.exact_sum z ⟨hz, Or.inl ⟨p, _, rfl, raw sign p le_rfl, hz.1⟩⟩
    · intro q
      exact ⟨B.source_precision i sign p _ _ [] hzero .path q,
        B.source_prefactor i sign p _ _ [] hzero .path q,
        B.source_cost_lower i sign p _ _ [] hzero .path q⟩
  · have hroot : j = C.firstBand := by
      apply Fin.ext
      have := C.firstBand_zero
      have hne : j.val ≠ p.val := fun h => houter (Fin.ext h)
      change j.val ≤ p.val at hj
      omega
    subst j
    refine ⟨0, (fun q => Fin.elim0 q), Nat.zero_le _, (fun _ => rfl),
      (fun q => Fin.elim0 q), ?_, (fun q => Fin.elim0 q)⟩
    intro z hz
    have h := Hilbert16.RootTargets.holomorphic_coordinate_defect
      ((probe_coupled_central_analytic (E i) sign p ell V z (hdom z hz)).differentiableAt)
    simpa using h

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
