import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Finite physical annulus subdivisions from normalized analytic rooms -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)
open Hilbert16.RegularSubdivision (RegAnn)

variable {d a n q : ℕ} {A : PolynomialFieldFamily d a}

theorem finite_factorRoom_subdivision_reg (P : ScalarIdentityPiece A)
    (ordinary : Space a → Space n) (X : ScalarProfiles a)
    (hstate : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hordinary : ∀ k, GloballySubanalyticOn P.region
      (fun x => ordinary (fun i => x (Fin.castAdd 2 i)) k))
    (hcoeff : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun i => x (Fin.castAdd 2 i))))
    (factors : Fin q → ScalarFactor a X.count)
    (hfactor : ∀ k, ∃ B : BoundedAnalyticField (n + X.count), ∃ center, ∃ radius : ℝ,
      ∃ hradius : 0 < radius, ∃ hroom : Metric.ball center (2 * radius) ⊆ B.domain,
        factors k = stateIndependentFactor B ordinary center radius hradius hroom)
    (hcover : ∀ x ∈ P.region,
      let p := fun i => x (Fin.castAdd 2 i)
      let Y := X.value p (P.coordinate x).1 (P.coordinate x).2
      ∃ k, complexify ((factors k).arguments p Y 0) ∈
        Metric.ball (factors k).center (factors k).radius) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, ∃ l : Fin q,
      (D.piece k).coordinate = P.coordinate ∧ (D.piece k).scalar = P.scalar ∧
        ∀ x ∈ (D.piece k).region,
          let p := fun i => x (Fin.castAdd 2 i)
          let Y := X.value p (P.coordinate x).1 (P.coordinate x).2
          complexify ((factors l).arguments p Y 0) ∈
            Metric.ball (factors l).center (factors l).radius := by
  classical
  choose B center radius hradius hroom hf using hfactor
  let arguments (x : Space (a + 2)) := Fin.append (ordinary (fun i => x (Fin.castAdd 2 i)))
    (X.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2)
  have hdef := scalarProfileArguments_definable P ordinary X hordinary hcoeff hstate
  have hcont (p : Space a) : ContinuousOn
      (fun z : Plane => arguments (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
    simpa only [arguments, Fin.append_left] using
      scalarProfileArguments_continuous P ordinary X hstate p
  have hcover' (x : Space (a + 2)) (hx : x ∈ P.region) :
      ∃ k, complexify (arguments x) ∈ Metric.ball (center k) (radius k) := by
    obtain ⟨k, hk⟩ := hcover x hx
    refine ⟨k, ?_⟩
    rw [hf k] at hk
    exact (stateIndependentFactor_room_iff (B k) ordinary (center k) (radius k)
      (hradius k) (hroom k) _ _).mp hk
  obtain ⟨D, hD⟩ := argumentRoomSubdivision P arguments hdef hcont center radius hradius hcover'
  refine ⟨D, fun k => ?_⟩
  obtain ⟨l, hl⟩ := hD k
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [hl]; rfl
  · rw [hl]; rfl
  · intro x hx
    rw [hl] at hx
    rw [hf l]
    exact (stateIndependentFactor_room_iff (B l) ordinary (center l) (radius l)
      (hradius l) (hroom l) _ _).mpr hx.2

/-- A finite family of normalized factors covering the actual argument
tuple produces a finite physical annulus subdivision. All chart identities
and actual frontiers are retained. Source: 09-subdivision.tex:233–269. -/
theorem exists_annulusRoom_subdivision_reg (P : ScalarIdentityPiece A) (ε : ℝ)
    (ordinary : Space a → Space n) (X : ScalarProfiles a)
    (hstate : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hordinary : ∀ k, GloballySubanalyticOn P.region
      (fun x => ordinary (fun i => x (Fin.castAdd 2 i)) k))
    (hcoeff : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun i => x (Fin.castAdd 2 i))))
    (factors : Fin q → ScalarFactor a X.count)
    (hfactor : ∀ k, ∃ B : BoundedAnalyticField (n + X.count), ∃ center, ∃ radius : ℝ,
      ∃ hradius : 0 < radius, ∃ hroom : Metric.ball center (2 * radius) ⊆ B.domain,
        factors k = stateIndependentFactor B ordinary center radius hradius hroom)
    (amplitude : Space a → ℝ) (clockPower : ℚ) (statePower : ℤ)
    (hlin : statePower = 1 → clockPower ≠ 0)
    (hamplitude : ∀ x ∈ P.region, amplitude (fun i => x (Fin.castAdd 2 i)) ≠ 0)
    (hnormalized : ∀ k p, (factors k).value p 0 0 = 1)
    (hprofile : ∀ k p Y z, (factors k).value p Y z = (factors k).value p Y 0)
    (hidentity : ∀ k x, x ∈ P.region →
      let p := fun i => x (Fin.castAdd 2 i)
      let τ := (P.coordinate x).1
      let z := (P.coordinate x).2
      P.scalar p (τ, z) = amplitude p * Real.rpow τ (clockPower : ℝ) *
        z ^ statePower * (factors k).value p (X.value p τ z) 0)
    (hsmall : ∀ x ∈ P.region,
      let p := fun i => x (Fin.castAdd 2 i)
      let Y := X.value p (P.coordinate x).1 (P.coordinate x).2
      (∀ j, |Y j| < ε) ∧
        (∃ k, complexify ((factors k).arguments p Y 0) ∈
          Metric.ball (factors k).center (factors k).radius) ∧
        ∀ k, |(factors k).value p Y 0 - 1| +
          |∑ j, (X.statePower j : ℝ) * Y j *
            fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1)| < ε) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, RegAnn (D.piece k) ε := by
  obtain ⟨D, hD⟩ := finite_factorRoom_subdivision_reg P ordinary X hstate hordinary hcoeff factors
    hfactor (fun x hx => (hsmall x hx).2.1)
  refine ⟨D, fun k => ?_⟩
  obtain ⟨l, hc, hs, hr⟩ := hD k
  refine ⟨{
    profiles := X
    factor := factors l
    amplitude := amplitude
    clockPower := clockPower
    statePower := statePower
    amplitude_nonzero := fun x hx => hamplitude x (D.subset k hx)
    positive_state := ?_
    normalized := hnormalized l
    profile_only := hprofile l
    bounds := ?_
    identity := ?_ }, ?_, fun j => ?_, hlin⟩
  · intro x hx
    simpa only [hc] using hstate x (D.subset k hx)
  · intro x hx
    simpa only [hc] using
      And.intro (hsmall x (D.subset k hx)).1 (And.intro (hr x hx) ((hsmall x (D.subset k hx)).2.2 l))
  · intro x hx
    simpa only [hc, hs] using hidentity l x (D.subset k hx)
  · obtain ⟨B, center, radius, hradius, hroom, hl⟩ := hfactor l
    show ∀ j : Fin (factors l).ordinaryCount, GloballySubanalyticOn (D.piece k).region
      (fun x => (factors l).ordinary (fun i => x (Fin.castAdd 2 i)) j)
    rw [hl]
    intro j
    exact globallySubanalyticOn_mono (hordinary j) (D.piece k).region_definable (D.subset k)
  · exact globallySubanalyticOn_mono (hcoeff j) (D.piece k).region_definable (D.subset k)


/-- A finite family of normalized factors covering the actual argument
tuple produces a finite physical annulus subdivision. All chart identities
and actual frontiers are retained. Source: 09-subdivision.tex:233–269. -/
theorem exists_annulusRoom_subdivision_def (P : ScalarIdentityPiece A) (ε : ℝ)
    (ordinary : Space a → Space n) (X : ScalarProfiles a)
    (hstate : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hordinary : ∀ k, GloballySubanalyticOn P.region
      (fun x => ordinary (fun i => x (Fin.castAdd 2 i)) k))
    (hcoeff : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun i => x (Fin.castAdd 2 i))))
    (factors : Fin q → ScalarFactor a X.count)
    (hfactor : ∀ k, ∃ B : BoundedAnalyticField (n + X.count), ∃ center, ∃ radius : ℝ,
      ∃ hradius : 0 < radius, ∃ hroom : Metric.ball center (2 * radius) ⊆ B.domain,
        factors k = stateIndependentFactor B ordinary center radius hradius hroom)
    (amplitude : Space a → ℝ) (clockPower : ℚ) (statePower : ℤ)
    (hamplitude : ∀ x ∈ P.region, amplitude (fun i => x (Fin.castAdd 2 i)) ≠ 0)
    (hnormalized : ∀ k p, (factors k).value p 0 0 = 1)
    (hprofile : ∀ k p Y z, (factors k).value p Y z = (factors k).value p Y 0)
    (hidentity : ∀ k x, x ∈ P.region →
      let p := fun i => x (Fin.castAdd 2 i)
      let τ := (P.coordinate x).1
      let z := (P.coordinate x).2
      P.scalar p (τ, z) = amplitude p * Real.rpow τ (clockPower : ℝ) *
        z ^ statePower * (factors k).value p (X.value p τ z) 0)
    (hsmall : ∀ x ∈ P.region,
      let p := fun i => x (Fin.castAdd 2 i)
      let Y := X.value p (P.coordinate x).1 (P.coordinate x).2
      (∀ j, |Y j| < ε) ∧
        (∃ k, complexify ((factors k).arguments p Y 0) ∈
          Metric.ball (factors k).center (factors k).radius) ∧
        ∀ k, |(factors k).value p Y 0 - 1| +
          |∑ j, (X.statePower j : ℝ) * Y j *
            fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1)| < ε) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, Hilbert16.RegularSubdivision.DefAnn (D.piece k) ε := by
  obtain ⟨D, hD⟩ := finite_factorRoom_subdivision_reg P ordinary X hstate hordinary hcoeff factors
    hfactor (fun x hx => (hsmall x hx).2.1)
  refine ⟨D, fun k => ?_⟩
  obtain ⟨l, hc, hs, hr⟩ := hD k
  refine ⟨{
    profiles := X
    factor := factors l
    amplitude := amplitude
    clockPower := clockPower
    statePower := statePower
    amplitude_nonzero := fun x hx => hamplitude x (D.subset k hx)
    positive_state := ?_
    normalized := hnormalized l
    profile_only := hprofile l
    bounds := ?_
    identity := ?_ }, ?_, fun j => ?_⟩
  · intro x hx
    simpa only [hc] using hstate x (D.subset k hx)
  · intro x hx
    simpa only [hc] using
      And.intro (hsmall x (D.subset k hx)).1 (And.intro (hr x hx) ((hsmall x (D.subset k hx)).2.2 l))
  · intro x hx
    simpa only [hc, hs] using hidentity l x (D.subset k hx)
  · obtain ⟨B, center, radius, hradius, hroom, hl⟩ := hfactor l
    show ∀ j : Fin (factors l).ordinaryCount, GloballySubanalyticOn (D.piece k).region
      (fun x => (factors l).ordinary (fun i => x (Fin.castAdd 2 i)) j)
    rw [hl]
    intro j
    exact globallySubanalyticOn_mono (hordinary j) (D.piece k).region_definable (D.subset k)
  · exact globallySubanalyticOn_mono (hcoeff j) (D.piece k).region_definable (D.subset k)

#print axioms finite_factorRoom_subdivision_reg
#print axioms exists_annulusRoom_subdivision_reg

/-- A finite family of normalized factors covering the actual argument
tuple produces a finite physical annulus subdivision. All chart identities
and actual frontiers are retained. Source: 09-subdivision.tex:233–269. -/
theorem exists_annulusRoom_subdivision_tag (P : ScalarIdentityPiece A) (ε : ℝ)
    (ordinary : Space a → Space n) (X : ScalarProfiles a)
    (hstate : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hordinary : ∀ k, GloballySubanalyticOn P.region
      (fun x => ordinary (fun i => x (Fin.castAdd 2 i)) k))
    (hcoeff : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun i => x (Fin.castAdd 2 i))))
    (factors : Fin q → ScalarFactor a X.count)
    (hfactor : ∀ k, ∃ B : BoundedAnalyticField (n + X.count), ∃ center, ∃ radius : ℝ,
      ∃ hradius : 0 < radius, ∃ hroom : Metric.ball center (2 * radius) ⊆ B.domain,
        factors k = stateIndependentFactor B ordinary center radius hradius hroom)
    (amplitude : Space a → ℝ) (clockPower : ℚ) (statePower : ℤ)
    {W : Set (ScalarIdentityPiece A)} {L : Set (ℚ × ℚ)}
    (htag : statePower = 1 → clockPower = 0 →
      (∀ j, (X.clockPower j, X.statePower j) ∈ L) ∧
      (∀ x ∈ P.region, ∀ k,
        let p := fun i : Fin a => x (Fin.castAdd 2 i)
        let Y := X.value p (P.coordinate x).1 (P.coordinate x).2
        |∑ j, (X.clockPower j : ℝ) * Y j *
          fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1)| < ε) ∧
      ∃ Q ∈ W, P.region ⊆ Q.region ∧ P.coordinate = Q.coordinate ∧ P.scalar = Q.scalar)
    (hamplitude : ∀ x ∈ P.region, amplitude (fun i => x (Fin.castAdd 2 i)) ≠ 0)
    (hnormalized : ∀ k p, (factors k).value p 0 0 = 1)
    (hprofile : ∀ k p Y z, (factors k).value p Y z = (factors k).value p Y 0)
    (hidentity : ∀ k x, x ∈ P.region →
      let p := fun i => x (Fin.castAdd 2 i)
      let τ := (P.coordinate x).1
      let z := (P.coordinate x).2
      P.scalar p (τ, z) = amplitude p * Real.rpow τ (clockPower : ℝ) *
        z ^ statePower * (factors k).value p (X.value p τ z) 0)
    (hsmall : ∀ x ∈ P.region,
      let p := fun i => x (Fin.castAdd 2 i)
      let Y := X.value p (P.coordinate x).1 (P.coordinate x).2
      (∀ j, |Y j| < ε) ∧
        (∃ k, complexify ((factors k).arguments p Y 0) ∈
          Metric.ball (factors k).center (factors k).radius) ∧
        ∀ k, |(factors k).value p Y 0 - 1| +
          |∑ j, (X.statePower j : ℝ) * Y j *
            fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1)| < ε) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε W L := by
  obtain ⟨D, hD⟩ := finite_factorRoom_subdivision_reg P ordinary X hstate hordinary hcoeff factors
    hfactor (fun x hx => (hsmall x hx).2.1)
  refine ⟨D, fun k => ?_⟩
  obtain ⟨l, hc, hs, hr⟩ := hD k
  refine ⟨{
    profiles := X
    factor := factors l
    amplitude := amplitude
    clockPower := clockPower
    statePower := statePower
    amplitude_nonzero := fun x hx => hamplitude x (D.subset k hx)
    positive_state := ?_
    normalized := hnormalized l
    profile_only := hprofile l
    bounds := ?_
    identity := ?_ }, ?_, fun j => ?_, fun hs ht => ?_⟩
  · intro x hx
    simpa only [hc] using hstate x (D.subset k hx)
  · intro x hx
    simpa only [hc] using
      And.intro (hsmall x (D.subset k hx)).1 (And.intro (hr x hx) ((hsmall x (D.subset k hx)).2.2 l))
  · intro x hx
    simpa only [hc, hs] using hidentity l x (D.subset k hx)
  · obtain ⟨B, center, radius, hradius, hroom, hl⟩ := hfactor l
    show ∀ j : Fin (factors l).ordinaryCount, GloballySubanalyticOn (D.piece k).region
      (fun x => (factors l).ordinary (fun i => x (Fin.castAdd 2 i)) j)
    rw [hl]
    intro j
    exact globallySubanalyticOn_mono (hordinary j) (D.piece k).region_definable (D.subset k)
  · exact globallySubanalyticOn_mono (hcoeff j) (D.piece k).region_definable (D.subset k)
  · obtain ⟨hexp, hclock, Q, hQ, hsubQ, hcQ, hsQ⟩ := htag hs ht
    obtain ⟨l', hc, hs', -⟩ := hD k
    refine ⟨hexp, fun x hx => ?_, Q, hQ, (D.subset k).trans hsubQ, hc.trans hcQ, hs'.trans hsQ⟩
    simpa only [hc] using hclock x (D.subset k hx) l

end Hilbert16.ScalarSubdivision
