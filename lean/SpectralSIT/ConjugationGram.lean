import SpectralSIT.Basic

namespace SpectralSIT
open Lean.Grind

/-- Reflection on frequency labels (possibly carrying block and mode indices). -/
structure Reflection (I : Type) where
  neg : I → I
  twice : ∀ i, neg (neg i) = i

abbrev Coeff (I K : Type) := I → Complex K

variable {I K P : Type} [Field K] (σ : Reflection I)

def J (x : Coeff I K) : Coeff I K := fun i => (x (σ.neg i)).conj
abbrev Fix (σ : Reflection I) (K : Type) [Field K] := {x : Coeff I K // J σ x = x}

theorem J_involution (x : Coeff I K) : J σ (J σ x) = x := by
  funext i
  simp [J, σ.twice, Complex.conj_conj]

theorem J_antilinear (a b : Complex K) (x y : Coeff I K) :
    J σ (fun i => a * x i + b * y i) =
      fun i => a.conj * J σ x i + b.conj * J σ y i := by
  funext i
  simp [J, Complex.conj_add, Complex.conj_mul]

theorem fixed_iff (x : Coeff I K) :
    J σ x = x ↔ ∀ i, x (σ.neg i) = (x i).conj := by
  constructor
  · intro hx i
    have := congrFun hx (σ.neg i)
    simpa [J, σ.twice] using this.symm
  · intro hx
    funext i
    simp [J, hx, Complex.conj_conj]

def CommutesJ (T : Coeff I K → Coeff I K) := ∀ x, T (J σ x) = J σ (T x)

def Symmetric (σ : Reflection I) (F : List I) : Prop :=
  ∀ i, i ∈ F → σ.neg i ∈ F

theorem reflection_perm {F : List I} (nd : F.Nodup) (sym : Symmetric σ F) :
    (F.map σ.neg).Perm F := by
  have hd : (F.map σ.neg).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro a b h he
    apply h
    simpa [σ.twice] using congrArg σ.neg he
  apply (List.perm_ext_iff_of_nodup hd nd).mpr
  intro i
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact sym j hj
  · exact fun hi => ⟨σ.neg i, sym i hi, σ.twice i⟩

def complexTotal (F : List I) (f : Coeff I K) : Complex K :=
  ⟨total F (fun i => (f i).re), total F (fun i => (f i).im)⟩

theorem conj_total (F : List I) (f : Coeff I K) :
    (complexTotal F f).conj = complexTotal F (fun i => (f i).conj) := by
  unfold complexTotal Complex.conj
  congr 1
  induction F with
  | nil => exact AddCommGroup.neg_zero
  | cons i F ih =>
    change -((f i).im + total F _) = -(f i).im + total F _
    rw [AddCommGroup.neg_add, ih]

def gram (F : List I) (G : I → I → Complex K) (x : Coeff I K) : Coeff I K :=
  fun u => complexTotal F fun v => G u v * x v

theorem gram_commutes {F : List I} (nd : F.Nodup) (sym : Symmetric σ F)
    {G : I → I → Complex K} (h : ∀ u v, G (σ.neg u) (σ.neg v) = (G u v).conj) :
    CommutesJ σ (gram F G) := by
  intro x
  funext u
  change complexTotal F (fun v => G u v * J σ x v) =
    (complexTotal F (fun v => G (σ.neg u) v * x v)).conj
  have reindex (f : Coeff I K) :
      complexTotal F f = complexTotal F (fun i => f (σ.neg i)) := by
    have p := (reflection_perm σ nd sym).symm
    unfold complexTotal
    rw [total_perm p, total_perm p (fun i => (f i).im)]
    simp [total, Function.comp_def]
  rw [conj_total, reindex (fun v => (G (σ.neg u) v * x v).conj)]
  simp only [h, Complex.conj_mul, Complex.conj_conj, J]

/-- The inverse argument needs no linearity beyond the given commutation. -/
structure GramSystem (σ : Reflection I) (K : Type) [Field K] where
  G : Coeff I K → Coeff I K
  inv : Coeff I K → Coeff I K
  left : ∀ x, inv (G x) = x
  right : ∀ x, G (inv x) = x
  comm : CommutesJ σ G

variable {σ} (A : GramSystem σ K)

theorem inverse_commutes : CommutesJ σ A.inv := by
  intro x
  calc
    A.inv (J σ x) = A.inv (J σ (A.G (A.inv x))) := by rw [A.right]
    _ = J σ (A.inv x) := by rw [← A.comm, A.left]

def restrictFix {T : Coeff I K → Coeff I K} (h : CommutesJ σ T)
    (x : Fix σ K) : Fix σ K :=
  ⟨T x.val, by rw [← h, x.property]⟩

theorem fixed_mutual_inverses :
    (∀ x, restrictFix (inverse_commutes A) (restrictFix A.comm x) = x) ∧
    (∀ x, restrictFix A.comm (restrictFix (inverse_commutes A) x) = x) :=
  ⟨fun x => Subtype.ext (A.left x.val), fun x => Subtype.ext (A.right x.val)⟩

def Bijective {X Y : Type} (f : X → Y) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ ∀ y, ∃ x, f x = y

theorem inverse_fixed_bijective : Bijective (restrictFix (inverse_commutes A)) := by
  obtain ⟨h₁, h₂⟩ := fixed_mutual_inverses A
  constructor
  · intro x y h
    rw [← h₂ x, ← h₂ y, h]
  · exact fun y => ⟨restrictFix A.comm y, h₁ y⟩

/-- Analytic interface at one sufficiently large length. The trial's observed
data are Gβ, and the type P ranges over regular profiles. -/
structure GramTrial (A : GramSystem σ K) (P : Type) where
  observe : P → Coeff I K
  reality : ∀ p, J σ (observe p) = observe p
  trial : Fix σ K → P
  evaluation : ∀ β, observe (trial β) = A.G β.val

theorem feasible_iff (T : GramTrial A P) (c : Coeff I K) :
    (∃ p, T.observe p = c) ↔ ∀ i, c (σ.neg i) = (c i).conj := by
  rw [← fixed_iff]
  constructor
  · rintro ⟨p, rfl⟩
    exact T.reality p
  · intro hc
    refine ⟨T.trial (restrictFix (inverse_commutes A) ⟨c, hc⟩), ?_⟩
    rw [T.evaluation]
    exact A.right c

/-- Angular integration against Y_mk, with constants killed only for m ≥ 1. -/
structure AngularProjection (X K : Type) [Field K] where
  proj : Nat → Nat → (X → K) → K
  add : ∀ m k f g, proj m k (fun x => f x + g x) = proj m k f + proj m k g
  scale : ∀ m k (a : K) f, proj m k (fun x => a * f x) = a * proj m k f
  meanZero : ∀ m k, 1 ≤ m → proj m k (fun _ => 1) = 0

theorem base_shift {X T : Type} (Y : AngularProjection X K) (m k : Nat)
    (hm : 1 ≤ m) (f : T → X → K) (base : T → K) :
    (fun t => Y.proj m k (fun x => f t x + base t)) = fun t => Y.proj m k (f t) := by
  funext t
  have h := Y.scale m k (base t) (fun _ => 1)
  simp only [Semiring.mul_one, Y.meanZero m k hm, Semiring.mul_zero] at h
  rw [Y.add m k (f t) (fun _ => base t), h, Semiring.add_zero]

end SpectralSIT
