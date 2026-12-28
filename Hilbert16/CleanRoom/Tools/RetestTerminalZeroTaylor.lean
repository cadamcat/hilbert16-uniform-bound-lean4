import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.JointUnknownJets
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.LiftedRawTaylorCoefficients
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails.RawTaylorCoefficientTail
import Hilbert16.Blueprint.FlagCalculus.RawTaylorFibers
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryCoefficientZero
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Tools.RetestTerminalFormulaLaw
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A zero original tail at the last owning band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

/-- A terminal label is the leaf of its full exponent vector. -/
theorem PacketLabel.leaf_terminalExponent {m : ℕ} (a : PacketLabel m) (depth : a.1 = Fin.last m) :
    PacketLabel.leaf m (a.terminalExponent depth) = a := by
  rcases a with ⟨j,α⟩
  change j = Fin.last m at depth
  subst j
  rfl

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {start : Fin (m+1)}

/-- An actual terminal raw child with a zero coefficient germ is zero
on all of its admitted representatives near the ordinary base. -/
theorem LaterTailAtlas.raw_terminal_zeroNear (U : LaterTailAtlas Tag F n b start)
    (sign : Bool) (a : PacketLabel m) (depth : a.1 = Fin.last m) (valid : IsLaterTailLabel start a)
    (zero : (U.tree.array sign).coeff (exponentOfCoordinates m (a.terminalExponent depth)) = 0) :
    ∀ᶠ t in 𝓝 (fun l => (b l : ℂ)), ∀ (r : (U.raw sign a).Representative) (x : ComplexSpace (n+k)),
      x ∈ (U.raw sign a).domain r → (fun l => x (Fin.castAdd k l)) = t → (U.raw sign a).value r x = 0 := by
  let ν := a.terminalExponent depth
  let v := U.coefficient sign ν
  have nearDomain : ∀ᶠ t in 𝓝 (fun l => (b l : ℂ)), t ∈ v.domain := v.domain_open.mem_nhds v.contains_germ
  have near := nearDomain.and (v.eventually_zero_nhds zero)
  filter_upwards [near] with t ht r x hx eq
  have label : PacketLabel.leaf m ν = a := a.leaf_terminalExponent depth
  subst t
  have read := U.terminal_identity sign ν
  rw [label] at read
  exact (read r x valid hx ht.1).trans ht.2

variable {q : ℕ}

private theorem jointUnknownWirtingerJet_zero {p : ℕ} (word : List (Fin q)) :
    jointUnknownWirtingerJet word (0 : ComplexSpace p × ComplexSpace q → ℂ) = 0 := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    funext x
    simp only [jointUnknownWirtingerJet,ih,fderiv_zero,ContinuousLinearMap.zero_apply,mul_zero,sub_zero,Pi.zero_apply]

/-- Every unknown derivative vanishes when its original local scalar
representative is zero near the independent input. -/
theorem originalUnknownJet_zero_of_local {v : ComplexSpace ((n+q)+k)}
    {f : LiftedFunction Tag ((n+q)+k)} {r : f.Representative}
    (zero : f.value r =ᶠ[𝓝 v] (0 : ComplexSpace ((n+q)+k) → ℂ)) (word : List (Fin q)) :
    originalUnknownJet f r word v = 0 := by
  let e := ordinaryGraphEquiv n k q
  have near : (fun z => f.value r (e z)) =ᶠ[𝓝 (e.symm v)] (0 : ComplexSpace (n+k) × ComplexSpace q → ℂ) := by
    have ht : Tendsto e (𝓝 (e.symm v)) (𝓝 v) := by
      have h := e.continuous.tendsto (e.symm v)
      rwa [e.apply_symm_apply] at h
    exact zero.comp_tendsto ht
  unfold originalUnknownJet
  rw [(jointUnknownWirtingerJet_eventuallyEq near word).self_of_nhds,jointUnknownWirtingerJet_zero]
  rfl

variable {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {s : Fin (m+1)} {U : LaterTailAtlas Tag F (n+q) (Fin.append b u) s}
  {j : Fin m} {a : ℝ}

/-- The actual final owning Taylor extraction preserves a zero original
array. Each raw derivative factor is independently zero on an ordinary
neighborhood. All correction factors may retain their original values. -/
theorem RawTaylorCoefficientTail.terminal_zero_of_parent_zero
    (K : RawTaylorCoefficientTail S U j 0 a) (last : owningTailStart j = Fin.last m)
    (startEq : s = j.castSucc) (request : PacketRequest m (n+q) k (Fin.append b u))
    (sign : Bool) (zero : ∀ ν, (U.tree.array sign).coeff ν = 0) :
    ∀ ν, (K.atlas.tree.array sign).coeff ν = 0 := by
  intro ν
  by_cases eq : ν = 0
  · subst ν
    apply Subtype.ext
    apply K.data.terminal_formula S.contextData request last j rfl sign (fun _ => 0) analyticAt_const
    let I := OwningRawTaylorIndex P U.coefficientFamily sign j 0 a
    let B (p : I) := PacketLabel.child j 0 (ofLex p.val.1).1
    have depth (p : I) : (B p).1 = Fin.last m := last
    have valid (p : I) : IsLaterTailLabel s (B p) := by
      subst s
      refine ⟨by change j.val ≤ j.val+1; omega,?_⟩
      intro l hl
      change l.val < j.val at hl
      let r : Fin j.val := ⟨l.val,hl⟩
      have same : l = r.castSucc := Fin.ext rfl
      rw [same]
      simp [B,PacketLabel.child]
    have near := eventually_all.mpr (fun p : I => U.raw_terminal_zeroNear sign (B p) (depth p) (valid p) (zero _))
    obtain ⟨W,read,opened,base⟩ := mem_nhds_iff.mp near
    filter_upwards [opened.mem_nhds base] with t ht r x hx proj
    let oldrep : RepresentativeAt (K.atlas.raw sign ⟨owningTailStart j,0⟩)
        ((K.atlas.raw sign ⟨owningTailStart j,0⟩).tag r) x := ⟨r,hx,rfl⟩
    obtain ⟨fixed,readFixed,_⟩ := (K.toFixed sign).sample oldrep
    rw [show (K.atlas.raw sign ⟨owningTailStart j,0⟩).value r x = fixed.value from readFixed]
    change fixed.representative.value x = 0
    unfold OwningRawTaylorRepresentative.value
    apply Finset.sum_eq_zero
    intro p _
    unfold OwningRawTaylorRepresentative.weight
    apply Finset.sum_eq_zero
    intro color _
    have rawDomain := ((fixed.representative.mem_domain x).mp fixed.contains p).1
    let π (v : ComplexSpace ((n+q)+k)) : ComplexSpace (n+q) := fun l => v (Fin.castAdd k l)
    have cont : Continuous π := continuous_pi fun _ => continuous_apply _
    have inRoom : π x ∈ W := by rw [show π x = t from proj]; exact ht
    have localZero : (U.raw sign (B p)).value (fixed.representative.raw p) =ᶠ[𝓝 x]
        (0 : ComplexSpace ((n+q)+k) → ℂ) := by
      filter_upwards [((U.raw sign (B p)).domain_open (fixed.representative.raw p)).mem_nhds rawDomain,
        (opened.preimage cont).mem_nhds inRoom] with v hv hW
      exact read hW p _ v hv rfl
    have vanish : originalUnknownJet (U.coefficientFamily.raw sign (PacketLabel.child j 0 (ofLex p.val.1).1))
        (fixed.representative.raw p) (List.ofFn color) x = 0 :=
      originalUnknownJet_zero_of_local localZero (List.ofFn color)
    rw [vanish]
    simp
  · by_contra hn
    exact eq (K.atlas.terminal_support (congrArg Fin.val last) sign ν hn)

#print axioms LaterTailAtlas.raw_terminal_zeroNear
#print axioms originalUnknownJet_zero_of_local
#print axioms RawTaylorCoefficientTail.terminal_zero_of_parent_zero

end Hilbert16.Blueprint
