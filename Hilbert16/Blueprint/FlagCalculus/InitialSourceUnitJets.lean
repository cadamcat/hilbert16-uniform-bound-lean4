import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.Blueprint.FlagCalculus.AffineSourceJets
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Unit bounds on actual coordinate-source jets -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
  {C : PacketCore Tag F n (0 : Space n)} {R : PacketRequest m n k (0 : Space n)}

/-- Every independent ordinary value in an initial source plan centered
at zero lies in the unit ball of the original ambient ordinary space. -/
theorem InitialSourcePlan.ordinary_norm_le_one (P : InitialSourcePlan C R)
    {z : ComplexSpace n} (hz : z ∈ P.working.ordinary.larger) : ‖z‖ ≤ 1 := by
  have h := P.ordinary_unit_radius z hz
  have hzero : (fun j : Fin n => ((0 : Space n) j : ℂ)) = (0 : ComplexSpace n) := by
    funext j
    exact Complex.ofReal_zero
  rw [hzero, dist_zero_right] at h
  exact h.le

/-- Every requested original affine raw jet is in the unit ball, at every
fixed independent order, on the whole actual band domain.
Source: 04-calculus.tex:95–127. -/
theorem initialSourceRawUnitJets (P : InitialSourcePlan C R) (i₀ : Fin n)
    (actual : ∀ sign α r x, x ∈ (C.raw sign α).domain r →
      (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd k i₀) else 0)
    {T : PacketTest F n (0 : Space n) P.working} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hd : z ∈ E.domain sign ⟨j.castSucc, α⟩) :
    ‖(E.raw sign ⟨j.castSucc, α⟩).jet word z‖ ≤ 1 := by
  classical
  have hjets := (E.raw sign ⟨j.castSucc, α⟩).originalSourceJets
    (fun x => if α = 0 then x (Fin.castAdd k i₀) else 0)
    (actual sign ⟨j.castSucc, α⟩) hd word
  rw [hjets]
  by_cases hα : α = 0
  · simp only [hα, ite_true]
    apply coordinate_jet_bound _ word _ 1 le_rfl
    simp only [PacketTest.input, Fin.append_left]
    exact (norm_le_pi_norm (T.ordinary.value z) i₀).trans
      (P.ordinary_norm_le_one (T.room_ordinary_range hz).2)
  · simp only [hα, ite_false]
    change ‖complexIndependentJet word (0 : ComplexSpace (n + k) → ℂ) (T.input z)‖ ≤ 1
    rw [complexIndependentJet_zero]
    simp

/-- Literal zero background atlases give zero actual background raw jets
on every requested domain. No formal-zero separation theorem is used.
Source: 04-calculus.tex:141–158. -/
theorem initialSourceBackgroundUnitJets (P : InitialSourcePlan C R)
    (zero : ∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Tag F n 0 0)
    {T : PacketTest F n (0 : Space n) P.working} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hd : z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩) :
    ‖(E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z‖ ≤ 1 := by
  have hzero : ∀ r x, x ∈ ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).domain r →
      ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).value r x = 0 := by
    change ∀ r x, x ∈ ((C.backgroundAtlas l).asLaterTail.raw sign ⟨j.castSucc, α⟩).domain r →
      ((C.backgroundAtlas l).asLaterTail.raw sign ⟨j.castSucc, α⟩).value r x = 0
    rw [zero l]
    intros
    rfl
  rw [(E.backgroundRaw l sign ⟨j.castSucc, α⟩).originalSourceJets
    (0 : ComplexSpace (n + k) → ℂ) hzero hd word, complexIndependentJet_zero]
  simp

/-- A background atlas whose zero-prefix raw function vanishes gives a zero
current background, with all independent jets, on every band room.
Source: 04-calculus.tex:141–158. -/
theorem background_jet_eq_zero_of_raw {b' : Space n} {C' : PacketCore Tag F n b'}
    {R' : PacketRequest m n k b'} {T : PacketTest F n b' R'}
    (E : PacketEvaluation C' T) (sign : Bool) (j l : Fin m)
    (hzero : ∀ r x, x ∈ ((C'.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩).domain r →
      ((C'.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩).value r x = 0)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    (E.background sign j l).jet word z = 0 := by
  rw [← E.background_zero_value l sign j word z hz,
    (E.backgroundRaw l sign ⟨j.castSucc, 0⟩).originalSourceJets
      (0 : ComplexSpace (n + k) → ℂ) hzero (E.background_zero_prefix l sign j hz) word,
    complexIndependentJet_zero]
  rfl

/-- Literal zero background atlases give zero current backgrounds, with all
independent jets, on every band room. Source: 04-calculus.tex:95–96,141–158. -/
theorem zeroBackgroundAtlas_background_jet {b' : Space n} {C' : PacketCore Tag F n b'}
    {R' : PacketRequest m n k b'} {T : PacketTest F n b' R'}
    (zero : ∀ l, (C'.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Tag F n b' 0)
    (E : PacketEvaluation C' T) (sign : Bool) (j l : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    (E.background sign j l).jet word z = 0 := by
  refine background_jet_eq_zero_of_raw E sign j l ?_ word hz
  change ∀ r x, x ∈ ((C'.backgroundAtlas l).asLaterTail.raw sign ⟨j.castSucc, 0⟩).domain r →
    ((C'.backgroundAtlas l).asLaterTail.raw sign ⟨j.castSucc, 0⟩).value r x = 0
  rw [zero l]
  intros
  rfl

#print axioms InitialSourcePlan.ordinary_norm_le_one
#print axioms initialSourceRawUnitJets
#print axioms initialSourceBackgroundUnitJets
#print axioms zeroBackgroundAtlas_background_jet

end Hilbert16.Blueprint
