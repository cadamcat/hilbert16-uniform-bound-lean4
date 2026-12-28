import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.Pending.CommonTerminalFamilies
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.Plan
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TargetWindow
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TargetsAlong
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Terminal families through arbitrary real targets

Finite labels, collars and normalizations are chosen before the target
sequence. The terminal windows preserve its actual inputs and central lifts.
Source: 03-separation.tex:1128–1147,1288–1299,1335–1427.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem separation_first_leaf_target_families_proof (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (construct : FirstLeafIsolationConstruction C D ν)
    (germs : (C.tree.array true).coeff ν = (C.tree.array false).coeff ν) :
    Nonempty (FirstLeafTargetPlan C D ν) := by
  classical
  obtain ⟨R₀, K, hjoins, hK, hroom, hcoefficient, common⟩ :=
    first_leaf_common_terminal_families C D ν first construct
  obtain ⟨plan, hplan⟩ := exists_first_leaf_plan D R₀
  refine ⟨plan, fun R => ?_, ?_⟩
  · exact (hplan R).trans (subset_closure.trans
      ((D.plan R₀).working.ordinary.closure_inside.trans (hroom.trans hcoefficient)))
  · intro R T indices hind
    obtain ⟨φ, hφ, hindices⟩ := Filter.strictMono_subseq_of_tendsto_atTop hind
    obtain ⟨T₁, hpoint, hlift⟩ := exists_targets_along T (hplan R) (indices ∘ φ) hindices
    obtain ⟨σ, lead, S, hσ, hlead, hlead_top, anchored, hinput, hlifts, hslow, -, hcert⟩ :=
      D.uniform_forward_anchors.forward_families.aimed.toCertifiedAimedFamilyClause
        0 Fin.elim0 R₀ T₁ (fun _ e => e.elim0)
    obtain ⟨N, chain, A, hselected, hisolated, hanchor, hcompact, hsame, hliftsA,
        hinner, hterminal⟩ := common S hcert anchored lead hlead hlead_top
    exact target_window_of_terminal_family D ν R₀ hjoins K hK hroom hcoefficient T indices
      φ hφ hindices T₁ hpoint hlift σ hσ lead hlead_top S hinput hlifts hslow N chain A
      hselected hisolated hanchor hcompact hsame hliftsA hinner hterminal

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
