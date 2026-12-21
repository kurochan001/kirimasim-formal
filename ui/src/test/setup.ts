import "@testing-library/jest-dom/vitest";
import { afterEach } from "vitest";
import { cleanup, configure } from "@testing-library/react";

afterEach(() => cleanup());

// findBy* and waitFor give up after 1 s by default: too short on a busy machine.
configure({ asyncUtilTimeout: 10_000 });

// jsdom has no layout; components scroll rows and console lines into view.
Element.prototype.scrollIntoView = function () {};

// Node 25+ exposes a partial global `localStorage` without `--localstorage-file`,
// which overrides jsdom's Storage; install a standard in-memory Storage shim for tests.
if (typeof window !== "undefined" && typeof window.localStorage?.getItem !== "function") {
  const mem = new Map<string, string>();
  const storage: Storage = {
    get length() {
      return mem.size;
    },
    clear() {
      mem.clear();
    },
    getItem(key: string) {
      return mem.has(key) ? mem.get(key)! : null;
    },
    key(index: number) {
      return Array.from(mem.keys())[index] ?? null;
    },
    removeItem(key: string) {
      mem.delete(key);
    },
    setItem(key: string, value: string) {
      mem.set(String(key), String(value));
    },
  };
  Object.defineProperty(window, "localStorage", { value: storage, configurable: true });
}
