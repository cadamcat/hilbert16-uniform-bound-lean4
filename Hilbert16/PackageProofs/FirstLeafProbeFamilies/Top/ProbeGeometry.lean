import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Tails and domains of ordinary probe families

Taking a tail preserves the actual targets and their lifts. The ordinary
inputs agree along the same packet path, and the common strip bound extends
to the closure of each terminal domain.
Source: 03-separation.tex:1128–1166,1288–1299.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- A tail keeps the independent targets and their real determinations.
Source: 03-separation.tex:1288–1299. -/
theorem shifted_targets {R : PacketRequest m n k b} (T : PacketTargets C R) (N : ℕ) :
    ∃ T' : PacketTargets C R, (∀ q, T'.point q = T.point (q + N)) ∧
      (∀ q, T'.lift q = T.lift (q + N)) := by
  have hmono : StrictMono (fun q : ℕ => q + N) := fun _ _ h => Nat.add_lt_add_right h N
  refine ⟨⟨T.firstBand, T.firstBand_zero, fun q => T.point (q + N),
    fun q => T.point_admissible (q + N), fun q => T.lift (q + N),
    fun q => T.lift_real (q + N), fun q => T.central (q + N),
    fun q i => T.logarithm (q + N) i, fun q i => T.background (q + N) i,
    fun q i => T.logarithm_real (q + N) i, fun q i => T.background_real (q + N) i,
    fun q => T.ordinary_range (q + N), T.flag.reindex (fun q => q + N) hmono,
    T.flag_saturated.reindex (fun q => q + N) hmono,
    fun q i => T.flag_scale (q + N) i, fun q i => T.flag_background (q + N) i⟩,
    fun q => rfl, fun q => rfl⟩

/-- The free logarithms and ordinary paths determine the independent input.
Source: 03-separation.tex:1148–1166. -/
theorem same_path_input {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R')
    (h : SamePacketPath T U) : T.input = U.input := by
  rcases h with ⟨hfree, _, _, _, _, hordinary⟩
  funext z x
  refine Fin.addCases ?_ ?_ x
  · intro i
    simp only [PacketTest.input, Fin.append_left]
    exact congrFun (congrFun hordinary z) i
  · intro i
    simp only [PacketTest.input, Fin.append_right]
    exact congrArg Complex.exp (congrFun (congrFun hfree z) i)

/-- The closed terminal domains retain the common strip height.
Source: 03-separation.tex:1128–1147. -/
theorem terminal_domain_closure_im_le {V : PacketPathSupply C D} {p : Fin m}
    {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    (T : ControlledTerminalFamily V p ell a last)
    (q : ℕ) {z : ℂ} (hz : z ∈ closure (T.domain q)) : |z.im| ≤ T.stripHeight := by
  have hclosed : IsClosed {w : ℂ | |w.im| ≤ T.stripHeight} :=
    isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
  have hsub : T.domain q ⊆ {w : ℂ | |w.im| ≤ T.stripHeight} := by
    intro w hw
    obtain ⟨⟨sign, hsign⟩, hleft⟩ := hw
    exact T.strip q sign w hsign hleft
  exact closure_minimal hsub hclosed hz

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
