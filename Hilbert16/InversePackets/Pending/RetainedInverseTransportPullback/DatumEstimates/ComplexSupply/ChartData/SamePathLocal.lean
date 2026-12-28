import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Local atom continuation with the original free path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Replace the ordinary input while retaining the whole original free path.
Source: 04-calculus.tex:695–713,751–786. -/
def samePathInput (P : FreePath F) (f : ℂ → ComplexSpace n) (z : ℂ) :
    ComplexSpace (n + k) :=
  Fin.append (f z) (fun j => Complex.exp (P.freeLog z j))

/-- The ordinary and free domains give continuity of the retained input.
Source: 04-calculus.tex:695–713. -/
theorem samePathInput_continuousOn {N : ℕ} (P : FreePath F) (J : OrdinaryTest n b N) :
    ContinuousOn (samePathInput P J.value) (J.domain ∩ P.domain) := by
  have ho := J.holomorphic.continuousOn.mono (inter_subset_left :
    J.domain ∩ P.domain ⊆ J.domain)
  have hf := P.freeLog_analytic.continuousOn.mono (inter_subset_right :
    J.domain ∩ P.domain ⊆ P.domain)
  apply continuousOn_pi.mpr
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [samePathInput, Fin.append_left, Function.comp_def] using
      (continuous_apply i).comp_continuousOn ho
  · intro i
    simpa only [samePathInput, Fin.append_right, Function.comp_def] using
      Complex.continuous_exp.comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

/-- The original sampled representative continues on an open neighborhood
of an interpolated input with the same target and free path. Its actual tag,
all independent jets, and the ambient germs are retained. The neighborhood
is local; no full band or history continuation is asserted.
Source: 04-calculus.tex:93–100,663–674,695–713. -/
theorem samePathAtom_localContinuation {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (Ev : PacketEvaluation C T)
    (c : PacketAtom C) {N : ℕ} (J : OrdinaryTest n b N) (z : ℂ)
    (hz : z ∈ c.domain Ev) (hJ : z ∈ J.domain) (hP : z ∈ T.path.domain)
    (hvalue : J.value z = T.ordinary.value z) :
    ∃ U : Set ℂ, ∃ E' : LiftedEvaluation c.function U (samePathInput T.path J.value),
      IsOpen U ∧ z ∈ U ∧ E'.lift = (c.evaluation Ev).lift ∧
      (∀ word, E'.jet word z = (c.evaluation Ev).jet word z) ∧
      ∀ (r : RepresentativeAt c.function ((c.evaluation Ev).lift) (T.input z))
        (s : RepresentativeAt c.function E'.lift (samePathInput T.path J.value z)),
        c.function.value r.representative =ᶠ[𝓝 (T.input z)] c.function.value s.representative := by
  have hinput : samePathInput T.path J.value z = T.input z := by
    change Fin.append (J.value z) _ = Fin.append (T.ordinary.value z) _
    rw [hvalue]
  obtain ⟨r, hr⟩ := (c.evaluation Ev).sample_representative hz
  let U := (J.domain ∩ T.path.domain) ∩
    (samePathInput T.path J.value) ⁻¹' c.function.domain r.representative
  have hopen : IsOpen U :=
    (samePathInput_continuousOn T.path J).isOpen_inter_preimage
      (J.domain_open.inter T.path.domain_open) (c.function.domain_open r.representative)
  have hpoint : z ∈ U := ⟨⟨hJ, hP⟩, by
    change samePathInput T.path J.value z ∈ c.function.domain r.representative
    rw [hinput]
    exact r.contains⟩
  let E' := Hilbert16.PacketCalculus.evaluationOfLocalCoverage c.function U
    (samePathInput T.path J.value) (c.evaluation Ev).lift (by
      intro w hw
      exact ⟨univ, r.representative, isOpen_univ, mem_univ _, r.same_lift,
        fun y hy => hy.2.2⟩)
  refine ⟨U, E', hopen, hpoint, rfl, ?_, ?_⟩
  · intro word
    have hnew := Hilbert16.PacketCalculus.evaluation_jet_at_representative E' hpoint
      ⟨r.representative, hpoint.2, r.same_lift⟩ word
    exact hnew.trans ((congrArg (complexIndependentJet word (c.function.value r.representative))
      hinput).trans (hr word).symm)
  · intro a d
    have hd : T.input z ∈ c.function.domain d.representative := by
      rw [← hinput]
      exact d.contains
    filter_upwards [(c.function.domain_open a.representative).mem_nhds a.contains,
      (c.function.domain_open d.representative).mem_nhds hd] with x ha hd'
    exact c.function.overlap a.representative d.representative
      (a.same_lift.trans d.same_lift.symm) ⟨ha, hd'⟩

end Hilbert16.InversePackets.DatumEstimates
