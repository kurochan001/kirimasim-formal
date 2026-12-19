use informal_polysec::{check_btor2_miter, PolySecConfig};
use std::time::Instant;

fn main() {
    // 1. 64-bit fused MAC equivalence: (a + b) * c + d == a*c + b*c + d (mod 2^64).
    let mac64 = "\
1 sort bitvec 64
2 sort bitvec 1
3 input 1 a
4 input 1 b
5 input 1 c
6 input 1 d
7 add 1 3 4
8 mul 1 7 5
9 add 1 8 6 spec
10 mul 1 3 5
11 mul 1 4 5
12 add 1 10 11
13 add 1 12 6 impl
14 neq 2 9 13
15 bad 14
";
    let m1 = informal_ir::parse(mac64).expect("parse mac64");
    let t0 = Instant::now();
    let r1 = check_btor2_miter(&m1, &PolySecConfig::default()).expect("polysec mac64");
    println!(
        "64-bit Fused MAC: {:?} in {:?} (domain={:?}, steps={}, peak_terms={}, cert_ok={})",
        r1.verdict,
        t0.elapsed(),
        r1.domain,
        r1.rewrite_steps,
        r1.peak_terms,
        r1.certificate.as_ref().is_some_and(|c| c.verified),
    );

    // 2. 32-bit GF(2) CRC/XOR equivalence.
    let crc32 = "\
1 sort bitvec 32
2 sort bitvec 1
3 input 1 d0
4 input 1 d1
5 input 1 d2
6 consth 1 EDB88320
7 xor 1 3 4
8 xor 1 5 6
9 xor 1 7 8 spec
10 xor 1 3 5
11 xor 1 10 6
12 xor 1 11 4 impl
13 neq 2 9 12
14 bad 13
";
    let m2 = informal_ir::parse(crc32).expect("parse crc32");
    let t1 = Instant::now();
    let r2 = check_btor2_miter(&m2, &PolySecConfig::default()).expect("polysec crc32");
    println!(
        "32-bit GF(2) CRC: {:?} in {:?} (domain={:?}, steps={}, cert_ok={})",
        r2.verdict,
        t1.elapsed(),
        r2.domain,
        r2.rewrite_steps,
        r2.certificate.as_ref().is_some_and(|c| c.verified),
    );
}
