import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PacketTestControls
/-! # Transporting finite test controls between chart backgrounds -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint

/-- Finite controls pass to a larger box when the two backgrounds agree on
all ordinary values in the original box.
Source: `04-calculus.tex:46–77`. -/
theorem PacketTestControls.change_background
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {W : PacketRequest m n k b}
    {background background' : ComplexSpace n → Fin m → ℂ}
    {box box' : Set (ComplexSpace n)}
    (hbox : box' ⊆ box)
    (hbackground : ∀ x ∈ box', background' x = background x)
    {M : ℝ} {p : ℕ} {εg : VanishingModulus} {T : PacketTest F n b W}
    (h : PacketTestControls background' box' M p εg T) :
    PacketTestControls background box M p εg T := by
  unfold PacketTestControls at h ⊢
  obtain ⟨hmem, hident, himag, hjet, hderiv, hdrift, hfree, hconst, hbuffer, hpolylog, herr,
      hrefBound, hordinary⟩ := h
  refine ⟨?_, ?_, himag, hjet, hderiv, ?_, hfree, hconst, hbuffer, hpolylog, herr, hrefBound,
      hordinary⟩
  · intro sign j z hz
    exact hbox (hmem sign j z hz)
  · intro sign j z hz l
    have hzbox : T.ordinary.value z ∈ box' := hmem sign j z hz
    rw [← hbackground (T.ordinary.value z) hzbox]
    exact hident sign j z hz l
  · intro sign j z hz him l
    have hzbox : T.ordinary.value z ∈ box' := hmem sign j z hz
    rw [← hbackground (T.ordinary.value z) hzbox]
    exact hdrift sign j z hz him l

end Hilbert16.MixedLayers
