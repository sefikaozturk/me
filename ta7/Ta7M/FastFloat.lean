/-!
# Fast conversion of large integers to `Float`

`Float.ofInt`/`Float.ofNat` take a slow, exactly rounded software path for numbers beyond 64 bits.
These untrusted versions split the number into 32-bit pieces (a few units of rounding error, which
the callers tolerate: they only use the result as a guess that is checked exactly).
-/
namespace Ta7P

def fofNat (n : Nat) : Float := go 8 n
where
  go : Nat → Nat → Float
    | 0, n => Float.ofNat n
    | f + 1, n => if n < 18446744073709551616 then n.toUInt64.toFloat else
        4294967296.0 * go f (n / 4294967296) + (n % 4294967296).toUInt64.toFloat

def fofInt (z : Int) : Float :=
  if z < 0 then -(fofNat z.natAbs) else fofNat z.natAbs

end Ta7P
