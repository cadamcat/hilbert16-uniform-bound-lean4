import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
namespace Hilbert16.Blueprint

private theorem liftedEvaluation_jet_nil_eq {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {D₁ D₂ : Set ℂ} {input₁ input₂ : ℂ → ComplexSpace d}
    (E₁ : LiftedEvaluation g D₁ input₁) (E₂ : LiftedEvaluation g D₂ input₂)
    (hlift : E₁.lift = E₂.lift)
    {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (hinput : input₁ z = input₂ z) :
    E₁.jet [] z = E₂.jet [] z := by
  obtain ⟨W₁, r₁, -, hzW₁, htag₁, hrep₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨W₂, r₂, -, hzW₂, htag₂, hrep₂⟩ := E₂.locally_represented z hz₂
  have h1 := hrep₁ z ⟨hzW₁, hz₁⟩
  have h2 := hrep₂ z ⟨hzW₂, hz₂⟩
  have hjet1 : E₁.jet [] z = g.value r₁ (input₁ z) := h1.2 []
  have hjet2 : E₂.jet [] z = g.value r₂ (input₂ z) := h2.2 []
  have htag : g.tag r₁ = g.tag r₂ := by rw [htag₁, htag₂, hlift]
  have hoverlap := g.overlap r₁ r₂ htag
  have hmem : input₁ z ∈ g.domain r₁ ∩ g.domain r₂ := by
    refine ⟨h1.1, ?_⟩
    rw [hinput]
    exact h2.1
  rw [hjet1, hjet2, hoverlap hmem, hinput]

/-- SameInputs identifies the entire independent input. At a point of the
response band, use domain_subset to evaluate the seed there as well.
The two local representatives have equal tags by logarithm_lift,
background_lift and response.lifts; overlap identifies their zeroth jets.
Use the evaluation identities and exponentiate for the scale equality.
Source: 03-separation.tex:106–109; 04-calculus.tex:90–100,141–158. -/
theorem PacketResponse.determination_values_eq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (response : PacketResponse A E) (i : ι) (sign : Bool) (j l : Fin m)
    (z : ℂ) (hz : z ∈ ((response.family.test i).geometry.room sign j).domain) :
    ((response.family.test i).geometry.determination sign j).logarithm l z =
        ((A.test i).geometry.determination sign j).logarithm l z ∧
      ((response.family.test i).geometry.determination sign j).scale l z =
        ((A.test i).geometry.determination sign j).scale l z ∧
      ((response.family.test i).geometry.determination sign j).background z l =
        ((A.test i).geometry.determination sign j).background z l := by
  have hinput : (response.family.test i).input z = (A.test i).input z := by
    rcases response.same_inputs i with ⟨hf, -, -, -, -, ho⟩
    dsimp [PacketTest.input]
    rw [← hf, ← ho]
  have hzA : z ∈ ((A.test i).geometry.room sign j).domain :=
    response.domain_subset i sign j hz
  have hlift_log : ((response.evaluation i).logarithm sign j l).lift =
      ((E i).logarithm sign j l).lift := by
    rw [(response.evaluation i).logarithm_lift, (E i).logarithm_lift]
    exact response.lifts i sign j
  have hjet_log := liftedEvaluation_jet_nil_eq
    ((response.evaluation i).logarithm sign j l)
    ((E i).logarithm sign j l) hlift_log hz hzA hinput
  have hlog : ((response.family.test i).geometry.determination sign j).logarithm l z =
      ((A.test i).geometry.determination sign j).logarithm l z := by
    rw [← (response.evaluation i).logarithm_identity sign j l z hz,
      ← (E i).logarithm_identity sign j l z hzA, hjet_log]
  have hscale : ((response.family.test i).geometry.determination sign j).scale l z =
      ((A.test i).geometry.determination sign j).scale l z := by
    dsimp [BandDetermination.scale]
    rw [hlog]
  have hlift_bg : ((response.evaluation i).background sign j l).lift =
      ((E i).background sign j l).lift := by
    rw [(response.evaluation i).background_lift, (E i).background_lift]
    exact response.lifts i sign j
  have hjet_bg := liftedEvaluation_jet_nil_eq
    ((response.evaluation i).background sign j l)
    ((E i).background sign j l) hlift_bg hz hzA hinput
  have hbg : ((response.family.test i).geometry.determination sign j).background z l =
      ((A.test i).geometry.determination sign j).background z l := by
    rw [← (response.evaluation i).background_identity sign j l z hz,
      ← (E i).background_identity sign j l z hzA, hjet_bg]
  exact ⟨hlog, hscale, hbg⟩

end Hilbert16.Blueprint
